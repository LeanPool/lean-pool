/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R05Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R05.PosY
/-- Packed bitset 0 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask0 : Nat := sunMask% [
  "64cfc477f7ff65c4ceffffff7df5f5f4c4d4efc4f4f4c4f464c5c4e4c4c4ffffff64e4cc6fc4ecffffff6e",
  "e6e6f4ecf474c4cce4c6f444c44d77f77f4dc44cffffff4ce44f4fc44d4fd44cd5d5fd44c44c44cc4e46cf",
  "4fffffff4fc46cffffff6ee66ef6eefeffffff65c4ffffffff7g17/4fece44ffcc4cfccc4cfccf45fddfd5",
  "fdfc44fccc44fefcc6feff6ffffff6fecc4ffccf46feee66fccf4ffffff77f7ffd7c4feffffff5ff4f456d",
  "4f456e4f4d6c4f456f5fcd6cff456c4f4ffe4fc5fc5f4g13/6cff476f6f6f6c4f46fef6677f77f67e66eff",
  "fffffee6feffffff66e666e6e6f666ef77ffffffe6e66677f77g13/7ff77ff6eef6ffffff66e6f645e65c7",
  "fff7f45e65cffffff4de65c45f6fc47e64cc5e6feffffff77f64d45f64c45f64cffe64dffffff45e6fff5e",
  "efc65ef6cf5e6fc4dcc5477f77f45c45cffffff4de45445d454cfcefdcdc4f4ffffff45c4d6cdfcdc4fc45",
  "f5fc454ffffff45ccf4f5ccf665cd5467e6f6c4c64fffff7f45c4efffffff4ce4ff4fc44f46e44fc4efffd",
  "5d55f4cc44f4cc44f44c44f4fc4dfffffff46c44ff6eeff66ef6f44e5fff6e6fef7f7fff5c4fcffffffdcf",
  "4f4d6cff5decefcdffefcd4f4f4d4c4f4d4c4f4d4c4fcffe7g15/4ccf4dccefcfcccfc54c44d77f77g13/5",
  "cef55d4c447feccddd4c4f55cc44554f44754c44576e66fdfc4ffffffff5ecf45f4ccf55fcc4f54c4f7fff",
  "fff77ff7f47cf4dffffffccefccf5df5556cf44c4cff44fdff4eeefeee6ef66cccfdc4fcf4fffffff54cf6",
  "4f4cff4f4cf44ffffffc5c44477f77f45c44cfffffffde44445c44f47c447c5c5f445c4cc4fdc4445c4464",
  "5c4fc4fc44fffffff4dc444f5ccf4f5e44445d4f44fc76f7fff7f5fe64g19/46e64fc4f6ff46c64f44ff6f",
  "44c66f66e6ffcfc64fffffff55d75ff4cfff44f64f44f6ff5ff55577f77g13/5df755ffffff46f645c4f4f",
  "544f445ccfccd44f44746f54d5ff445ffffff44f445f6fcf544f44564f4ffdfeffcffffffffe7fefffffff",
  "feff55feff4ffffffdffff5ffffff5fe7f47fe7f67ff7ff5feff4ffffff5ffff5fffff5ffffff5ffff6fff",
  "fff7ff77f47d44cffffff4ef4e447d64446fc44c6d4f466ff66g12/46d44f6fd4f4ffffff47d44ff6dcf44",
  "6d444cfdcfcdfff457fff7f5def4dfffffffcef4d7cefc4feef44ddeff45fef44ffff6cffffffdfefcc5ff",
  "ffcffffff5eef4cfdeff65cff447ceff4g114/77f77f45d4fcffffff4df44445f4f447d44fc5d4f4c5de44",
  "45d444ffffff4fd44ccfdcccffffff45d444f7fefe65d44cc5f4f4cceffeffffffcdcffcffffffdceffccc",
  "cffccecffecccffccccffccdfffcffffffcccffccfcffcffffffeccffcffffffcdcfffcccffe"]

/-- Packed bitset 1 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask1 : Nat := sunMask% [
  "64cfc477f7ff65c4ceffffff7df5f5f4c4d46fc4f4f4c4f464c5c464c4c4ffffff64e4cc6fc4ecffffff6e",
  "e6e6f4ecf474c4cce4c6f444c44d77f77f4dc44cffffff4ce44f4fc44d4fd44cd5d5fd44c44c44cc4e46cf",
  "4fffffff4fc46cffffff6ee66ef6eefeffffff65c4ffffffff7g17/4fece44ffcc44fccc4cfccf45fddfd5",
  "fdfc44fccc44fefcc6feff6ffffff6fecc4ffccf46feee66fccf4ffffff77f7ff57c4feffffff5ff4f456d",
  "4f456e4f4d6c4f456f5fc56cff456c4f4ffe4fc5fc5f4g13/6cff476f6f6f6c4f46fef6677f77f67e66eff",
  "fffffee6feffffff66e666e6e6f666ef77ffffff66e66677f77g13/7ff77ff6eef6ffffff66e6f645e65c7",
  "fff7f45e65cffffff4de65c45f6fc47e64cc5e6feffffff77f64d45f64c45f64cffe64dffffff45e6fff5e",
  "efc65ef6cf5e6fc4dcc5477f77f45c45cffffff4de45445d454cfcefdcdc4f4ffffff45c4d6cdfcdc4fc45",
  "f5fc454ffffff45ccf4f5ccf665cd5467e6f644c64f7fff7f45c4efffffff4ce4ff4fc44f46e44fc4efff5",
  "5d55f4cc44f4cc44f44c44f4fc4dfffffff46c44ff6eeff66ef6f44e5fff6e6fef7f7fff5c4fcffffffdcf",
  "4f4d6cff5decefcdffefcd4f4f4d4c4f4d4c4f4d4c4fcffe7g15/4ccf4dccefcfcccfc54c44d77f77g13/5",
  "cef5554c447feccddd4c4f55cc44554f44754c44576e66fdfc4ffffffff5ecf45f4ccf55fcc4f54c4f7fff",
  "fff77ff7f47cf4dffffffccefccf5df5556cf44c4cff44fdff4eeefee66ef66cccfdc4fcf4fffffff54cf6",
  "4f4cff4f4cf44ffffff45c44477f77f45c44cfffffffde44445c44f47c447c5c5f445c4cc4fdc4445c4464",
  "5c4fc4fc44fffffff4dc444f5ccf4f5e44445d4f44fc76f7fff7f5fe64g19/46e64fc4f6ff46c64f44ff6f",
  "44c66f66e6ffcfc64fffffff55d75ff4cfff44f64f44f6ff5ff55577f77g13/5df755ffffff46f645c4f4f",
  "544f445ccfccd44f44746f54d5ff445ffffff44f445f6fcf544f44564f4ffdfeffcffffff7fe7fefffffff",
  "feff55feff4ffffffdffff5ffffff5fe7f47fe7f67ff7ff5feff4ffffff5ffff5fffff5ffffff5ffff6fff",
  "fff7ff77f47d44cffffff4ef4e447d64446fc44c6d4f466ff66g12/46d44f6fd4f4ffffff47d44ff6dcf44",
  "6d444cfdcfc5fff457fff7f5def4dfffffffcef4d7cefc4feef44ddeff45fef44ffff6cffffff5fefcc5ff",
  "ffcffffff5eef4cfdeff65cff447ceff4g114/77f77f45d4fcffffff4df44445f4f447d44fc5d4f445de44",
  "45d444ffffff4fd44ccfdcccffffff45d444f7fefe65d44cc5f4f4cceffeffffffcdcffcffffffdceffccc",
  "cffccecffecccffccccffccdfffcffffffcccffccfcffcffffffeccffcffffffcdcfffcccffe"]

/-- Packed bitset 2 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask2 : Nat := sunMask% [
  "7ffff77fffff7fddg15/dfdd7g23/7ffffff7fffffffddfdg13/dfdf5fffdfffddff566fe6fffffff5ffd7",
  "fffffffeeee6f4ffc4f5fdd5dg12/66fe6e57ff5fffffffffccefffffffeeeeeef7g10/75ddg222/6eg30/",
  "7fe6f6g23/77ff77g16/7g17/7f777ff7f7fffff77f77fffffffffe67e7ffefe77e6feg12/77ff7f77ff7f",
  "77fffeffeefffffffff7e7fff7g11/7f7ffeffffffff7ff55d55fffffffefe77f45fd5fcfcg15/67e7ffdd",
  "fddf4fcf5fffcdffffffffe7effff5ddfff5dd7f77f7g111/efefefff7fffff7fffffffffefefefefff7df",
  "fffdg13/efff6ffffffffe7feffeg16/dfdf5ddfffdfdfdfd7effef7g24/efef7fededdg12/7ffee75ffdd",
  "57fffefdfdeg15/dfdf5dfddff5fddf7fffffff7fffff7df5fffffffeeeffef5ff5f7ecf4g13/eeefeef7f",
  "f7fedcfdcffcfcg11/eef5dffdf5df7dffffffeffeee77f7ffdddddfffffffffe66e45fdff5fd557g12/6f",
  "fe675ff55745c5fcg12/efe6e6f5dffff5f57555d5ff6g11/5ff77g37/6fff6f7ff77fffffffdfdecg14/d",
  "dfffddf77f5ff7g30/7fffffff66f6eg13/eefeef55f55f4ff5ffdffccffffffff6f6effffdffd5f57f75f",
  "5fffffffefffffffff7g10/effffffff6g20/eff67ffff77ff7ffdfeffcg11/7g12/5ffff7g113/77fffff",
  "7g18/effeefeefc4g24/dfefccdffffcg13/dfff7g11/7g114/77f7ff57g10/eff66f45fef657f4eg13/67",
  "f666fffffffff56cdffcefffffffe7fee6f7fffff7f57df5f5f5eefffeffffffdddg10/eeffeecfffecfcf",
  "feg12/eg12/dcffcdfcffcffffffefefffffffffdfdfffffffff"]

/-- Packed bitset 3 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask3 : Nat := sunMask% [
  "7g11/7fdg59/dg16/dg11/ddg15/5ffdfffffffffeefff5ffd5ffffddg34/ceg286/eg47/7g46/e6fffffe",
  "feffeeg31/effeefffffffff7f7g17/7g15/ddfdg13/5fff5fffdg29/dfdfffdg22/5df7f7g116/efffff7",
  "fffff7fffffffffefefffeg42/eg18/dffdffffffdfdffffffeg26/effffffdfdg33/dg27/5fdff7ffffff",
  "f7fffff7dfdg14/5ff5fffdfdg26/ddfdfffdfdg15/dffdf5ff7dg10/eg22/eg10/dfdg27/cffcg29/dffd",
  "g15/7ff7g60/eg14/dfffffdf77g46/eg29/dfffffcdffffffff7fffffffdfff5fd7f77fffffffffefffff",
  "ffff7g10/effffffffeg38/effcg24/5ffff7g120/7g18/effffffefdg27/efdg20/dg136/57g16/55ffff",
  "fffdg31/dfffdfffffffff7g11/7fd7df5f5fdeffffeffffffdg18/cg36/effeffeffeg30/"]

/-- Packed bitset 4 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask4 : Nat := sunMask% [
  "7g11/7fdg19/dg39/dg16/dg11/dffff7g11/5g15/7f5fff5fdfffdg13/7fff7g399/eg11/eg16/7g18/eg",
  "10/7eg21/eg13/dfdg11/7f5fff5fcfcg15/77g10/efcfdg14/7effffdfffff5df7g140/efffffeffffdg3",
  "7/eg21/ddg50/dg13/7g41/dfdfff5fdg10/7fffff7dfdfffffffeeeffff5ff5fffcfcg26/dcfdfffefdg1",
  "5/dffff5ff7g115/7g11/7g63/eg14/dfffffdffff7g41/eeg28/efffffffffdffffffff7g17/7g30/eg47",
  "/eg27/5g125/7g18/efffffeeg31/dg20/dg136/5g17/55ffffdg17/77g29/7g11/7fffff5g17/ddg16/cf",
  "fffefeg28/dcg27/dg11/"]

/-- Packed bitset 5 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask5 : Nat := sunMask% [
  "7fffff7g59/7g24/dg11/dffff7g11/7g17/5fffdf5fdfdg33/dg27/7g259/eg95/ef7fffffffffeg35/eg",
  "11/eg21/eg11/5fdf5fffffffefefff4fff5fcfcg27/6fcf5fffefffffffffe7eg11/df7g151/dg31/efff",
  "ffeg21/dg11/7fffff7g89/dfdfff5fdg10/7fffff7df5fffffffeeeffff7ff5ffecfcg26/dcfdfffcfcg1",
  "1/efffdfffffdf7fffffffeg27/6ff7ffff7fff7g25/67g34/7fffff6g11/5fff7g59/eg14/dffffdg47/6",
  "6ffeg25/6fffffdfffeffffffff6ffefffffffdfff7g33/eg39/7fffffffeg27/5g119/7fffff7g18/effe",
  "ffeefeg27/efcfdg18/dg131/7fffff7g23/7g47/7g17/dfffffeg11/ddg10/eefffeeffffcfdg29/eg15/",
  "efeg11/dfffffffff"]

/-- Packed bitset 6 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask6 : Nat := sunMask% [
  "7g11/7g64/dg13/dfffdfffffffdg16/7g13/efff5ffddffffddg34/ceffffffffeeeeeg273/6f7g66/7ff",
  "f7f7fffff7g17/7g91/d55g13/5ffd5fffdg29/dfdfffddg21/ddf7g124/7fffff7fffffffffefffffeg42",
  "/eg16/dfdffddfffffdfdff7g34/7ffffddg49/dg10/dffdg16/df5g14/dff5fffdf5g26/ddfdfffdfdg14",
  "/ddffdfdff7dffffffeffeeg22/6ff5dfffffff757g25/dfffcg19/dfffffdfffddg20/77g58/eeg14/dff",
  "fffdg49/eeg31/dffcdg16/dfffdff7ffdfdg17/7g10/eg45/dfeffcg24/dg125/7g18/effffffeff7g26/",
  "efdcfffffdg147/7g21/dfefffff4g31/cfffdg11/ef6g11/dfdfdfdeg11/ddg11/eeffeeeg36/effeg12/",
  "efeg21/"]

/-- Packed bitset 7 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask7 : Nat := sunMask% [
  "fffffff7fffff7dfffffffff7dg12/dg31/ddffdffdg13/5fffd7ffffffddffdg12/ddf5dffffffffcefff",
  "7ff77ffff44g34/cecg13/7g247/7g23/6g44/7ff7g20/7g12/7f7ffffffff7ff6ff77f6fefff77g28/efe",
  "fffeffffffff7ff7ffffffff7fff7ffffffe7fff7ffff7fffdd5dffffffffdfdg10/dg29/dddfdfdddffff",
  "fffd5fdffffffff77ff7g117/eefffff7fffdd5g11/6fffeefffffdg30/effffeg21/dccefffdcdff7g23/",
  "7ffffff7f7fffffddg34/dg15/7fdffffffffdffdfffffffff7fffff7dfdffffffffdfffdf7ff7fffdf5g2",
  "6/ddfdfdfdfdfffffff5ffffdf5dffdf5ff5dg20/dg12/6fc67e6ffffd75g26/ddffdg12/5dd7ddf5dffdf",
  "df75dcfdffcg15/7dg22/64g28/effffdfdg14/dfffffdff4g46/eeg29/effffefffffffff7fff7fffffff",
  "6fe6fefffffffeg12/7g10/effdfffffeg36/dfeffcffffff5ffffdg12/dffffefffffffff7g14/7ef4ff6",
  "7f66eg32/dccfffdefcffffff57dddff7fdff4fd4cdffdffcg30/7eeff6ffef7g27/efddfffffcg26/effc",
  "g120/ddfdg14/6ff7f6fff5cg29/ccdffdfcffffff5dfdf5fffffffffdccfdfdfcg12/dg12/cfffeeefffe",
  "g35/edffffeg19/dffffddffff"]

/-- Packed bitset 8 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask8 : Nat := sunMask% [
  "fffffff7fffff7g10/7g66/7g41/eeg64/7g340/7g12/7g10/7g59/7g23/7g242/eg41/effffeg29/eg27/",
  "7g66/7g29/7g70/7g50/efeg147/eg108/effffeg26/eg31/eg47/efffffffff7g22/eg91/7g84/eg35/eg",
  "195/7g131/"]

/-- Packed bitset 9 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask9 : Nat := sunMask% [
  "g14/dfffffffff7g49/dg16/dg11/ddg15/dff5fffffffffcefff7ff77g40/ceg14/7g316/7ff7g20/7g12",
  "/7g10/7ff6ff7ff7g35/efefffeffffffff7ff7g19/e7g12/ddfdffffffffdg44/dfffdfffffffffddg11/",
  "7ff7g117/eefffff7fffff7g11/eg41/effffeg21/dffffffdedg26/7ffffff7g59/7g10/dg18/7dg10/df",
  "ffdf7ff7g32/ddfdfffdfdg12/dfffffff5ff7g21/dg12/efcg38/dffdg14/dfddffdg11/dg18/7g75/dff",
  "fffdff7g82/efffffffff7fff7fffffff7ff7fefffffffeg12/7g10/effdg44/efffffffff5ffffdg12/df",
  "fffeg24/7fffff77f77g33/dddfffdffdffffff57dddff7ffffdfdfffffdffdg68/efdg33/eg123/ddfdg1",
  "4/7ff7f7g34/ddfffdffffffff7g14/dfffdfdfdg108/"]

/-- Packed bitset 10 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask10 : Nat := sunMask% [
  "g24/7dg51/dg13/dfffdfffffffdfffdg25/cefff7fff7ffffd5g34/cecg285/eg68/7g23/7g59/7g36/dd",
  "ddffffffffdfdg10/dg29/dddfffddffffffffdffdg130/eg71/eg21/dffffffdfdff7g23/7g14/ddg34/d",
  "g26/dffdg18/dffffffffdfffdffff7fffdf5g26/ddfffffdfdfffffffdffffdfddffdfffffdg33/efc7ff",
  "fffffff5g43/5fffddfdfffffffffddg74/effffdfdg14/dg55/eeg34/eg34/eg23/effdg44/effcffffff",
  "5ffffdg12/dg39/7g33/dddfffdffdffffffdfdddffffdffdfdffdfffffdg30/7ffff7ffef7g27/efddfff",
  "ffcg29/dg120/dg17/7ffffffffdcg29/ccfffdffffffff7ffff7g11/dfffdfdg108/"]

/-- Packed bitset 11 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask11 : Nat := sunMask% [
  "g147/c4g34/dg707/eg41/effffeg22/eg49/dg35/dg29/dg31/dg10/5g48/dg10/dg34/efcg10/5g47/dg",
  "11/dg23/dg22/e4g28/eg30/cg46/eeg34/eg24/eg33/effdg44/eg14/dg17/eg25/eg43/dcffffffeffff",
  "fffffddffffdffffffeffffffcg40/7g27/efddfffffeg29/cg123/dg23/dcg29/cffffdfeg22/cffffdfc",
  "g108/"]

/-- Packed bitset 12 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask12 : Nat := sunMask% [
  "633fff791f9f680f9fffffffe22fff643f9f6f4fcf622faf701fcf6f2fafffff9f64cfefe44ffff15f9f67",
  "6fef795fffe85f8f711fff6a3fff593f9f482f3fffffffea2f2fccbf0f4b3f0f4f2f2ffe2fef6a2f2fffff",
  "ffcf6f0fca2f0ff82f0f6e2f2f7b3f1fffffff79bfffeabfffd9ff9fc88f9fffffffeaafefcc9f8fca9faf",
  "d99fbfd88fffeeafaffbbfbg14/8ff9feeafafd99fbff8df8ff99fffffffff5f1f5fc00f5fffffffe22f6f",
  "641f4f420f5f408f6fffffff7b2f6f713f5f400f5f40ff4ff01f4feeffff591f5fc0ff4f711ffffa3fff7f",
  "3fbf7aaf3fffffffffaf3fffffff7f2f2f7e2f2g14/bbfbf7b2f2f7eff6fffffff7ffffffb3f3ffa7f2f7f",
  "7ffff33g11/2f3ffffffff2af2ff73f2ff22faffffffff22f6ffb3f7ff3ff3ff6efffff2faffaafaff62fa",
  "ffb7f3ff2ffffff7fffeabfffd55f5f444f5fffffffe6af2f4f1f0f420f8fcc8faf5f2f4f6a2faf593f1f4",
  "10f0ffffffff80f1f662f2f591f1fc45f4ff33ffff3g10/5f1f1ffffffff33f3f5f5f5fdf9f9f733fbf531",
  "fdf7bbf3f5b3f1f571f3f511f1ff55f5f773f3f595f1ff77f3ff99fff623fff519f1ff44f1fffffffeaafa",
  "f441f0f438f8fc88faf522f4feabfaf733f3fc88f8f622f2ff44f4f662f2f5bff5fc05f0ffffffff33fff5",
  "5g17/33fff551fff531fff511fff511fff7b3fff513fff513fffd99ffff11fffffffff591fffd15fff7f1f",
  "ff7f7ffff35f5f404f5fffffffe2ef6f447f4f4a4f4f404fff5f4f4f6a6f6f5f7f7ff04f5fd04f4ff04f4f",
  "666f6ffbdf5fd05f4fffffff623fff733f3feaafbffffffff22f2f763f2f622f2f622feffeefef6e6f6f73",
  "3fff622f3f623f2ff22f2f666f2fffffffe27f2f733fff7f7fff7f7f7f544f7ffffffff66f6fdc9f8fffff",
  "ff500f2f500f4fffffff557f5fffffff501f0ff88f8fffffff591f9fd05f0f739fff623fff511f1f523f1f",
  "ffffffe67f6f441f0f421f8fcf5fffffffff6a3f2f517f1f401f0f501f8ff01f0f663f2f5f5f5fe27f2f71",
  "1fff623fff51ff1f400f1ffffffff22f2f441f0ff20f0f410f3f511f5ffb3f3f513f1ff3ff3f400f0ff20f",
  "2f762f2f5b1f1fe27f2f71g112/7affff595f5f580g10/a2f6fdc9fcfda0fcf5c1f7fdc4f4fff6fef593ff",
  "f580f4f590ffffa0f6f7effffd91ffff85fcf791ffffbbfff71ff1f711f1ffffffffb3f3f551f1ff31f1f5",
  "1ff7f593f7fffbfbf733f3f51ff1fdf1ffff19f1f773f3f591f1ffb7f3f751ffff2ffff511f1f4f0f1ffff",
  "fffe22f2fc41f0f420f0f402f2fd00f4f6a2f2f513f1fc02f0fcaff8ffc1f0f666f6ffb3f3fc05f0f757ff",
  "f7a3fff511f1f600g10/2af2f441f0f430f0f400f3fd88fcf6aff6f51ff5f408f0ffffffff00f4f672f3f5",
  "93f1fcf7f0fffffff"]

/-- Packed bitset 13 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask13 : Nat := sunMask% [
  "ffffffff5g17/7g17/7g11/7g17/5fffff7fffff7fffff5g118/dg16/dfffdffffffffeefeg13/dfdg34/e",
  "fffffeefefffdfffffdg15/df5fffd5g10/efeffff6g10/c4g29/6fffff67fffeefffffd7fffcfffffff7f",
  "fffeffffff7g35/7g28/effeg15/7fffff7fffff7g53/6fefff7g17/7feffeeffffeefefff7g11/7ffffef",
  "fffff5g16/6eg16/edfffff6fcfffffffff7g16/eeffff66fefff5g10/77g28/77fffdg12/7ffffffdfdg1",
  "9/df5fdff77ffff77fffddffffff7g22/7ffdfffffffefefeg14/dffefff6feg21/6feff76ffff76ffffff",
  "fffef7g15/ddg18/7g15/dd7g15/ddg28/df7fffdf5fffffdg11/7ffffdffdg11/eff7g24/7g16/56fdfff",
  "6fffefeg11/7fffffffffefffffff7g16/7g16/eeffefffefefff7fffff7g13/eff6efffe66fefffffffef",
  "7g17/7g17/7fffdg11/dfdfffff7g21/dfffdg17/dg13/e7ffffdfffffd7ffdfffffffe77fffdfffeg25/d",
  "dg10/df7feff77fffe77fffffffffef7ffff57ffff6fffffdfffff5ffdffffffff6ffeff7g11/5ffffffff",
  "dffffffffdffdffffffff4ffcff6fffff6ffefffffdffffffff5g113/effffdf5fffdg12/e6fefdeffeg13",
  "/df5fcfff7fffff7fffffffffdd5ffffe6fffffffffdd5fffff5g16/dg18/7fffd7g10/ddffffdf7g11/7g",
  "22/77fffdf7fdffffffffdg113/effffff5g22/eg11/e5g34/e7g11/7g15/"]

/-- Packed bitset 14 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask14 : Nat := sunMask% [
  "g228/dfffdg11/eg13/dfdg40/effefffffffffdg22/7g10/efeffff6g10/d5g29/eg10/eeffffff7g11/7",
  "ffffeffffff7g35/7g28/eg18/7fffff7fffff7g53/6fefff7g17/7ffffeefffffffefff7g11/7ffffefff",
  "fff7g35/dfffff6feg26/eeffff67fefff7g11/7g33/dg12/7g28/df5ffff77ffff77g34/7ffdg11/eg14/",
  "dffffffffeg32/7g203/76fffffffffeg13/7g34/7g90/7g21/dg11/dfdg27/dg35/e7g11/7g12/7g47/7f",
  "fff77fffe77g11/7fffff7g544/effffff7g22/eg12/5g34/e7g11/7g15/"]

/-- Packed bitset 15 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask15 : Nat := sunMask% [
  "g228/dfffdg25/dg42/eefefffdfffffdg22/7g10/efeffff6g10/d5g29/eg10/eeffffff7g11/7ffffeg7",
  "1/eg18/7g11/7g59/7g17/7fefffffffffefeg15/7ffffeg48/6feg32/66fefffdg11/7g46/7ffffffdg23",
  "/5g10/77ffffdg29/7g14/eg47/eg37/dg19/7g33/dg35/df5g40/7g41/76fffffffffefeg11/7g125/7g1",
  "7/7g45/dfffdg32/7ffffdffffff7g12/7fffdg29/ddg10/df7fefffffffe7g10/ef7fffff7g16/5ffdg11",
  "/eff7g11/5ffffffffdffffffffdffdffffffff7ffcg17/dffffffffdg113/effffdf5fffdg13/6ffffeff",
  "eg15/5fcfff7fffff7fffffffffdd5g15/dd5g232/effffff7g22/eg76/"]

/-- Packed bitset 16 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask16 : Nat := sunMask% [
  "6fffff7fffff7ddfdffffffffeefff6cffdffffffffeg22/7eefeffccfffffffffefefeffddfffffffff7d",
  "ffff7fffff5fffff7fff7g11/7fdfff5f5fff5f5g11/7fff7g11/5fffff7g11/7fffff7fffffff7dg10/df",
  "ffffdddfdfffffffeeeffffcffcfceffefddg40/eeeffffddfffffdffffdg10/5fffffd7dfffffffffefff",
  "ff66ffff47efff46g10/7fffff77ffffefdfff76g10/eeffffffdfffdfffff7ffffffeffff7g29/7fef6f7",
  "eg29/eg28/7g31/ef6fffffffffefeg17/7g17/efffffffffefefffff7g13/eeffffd7ffff5fdf5fffffff",
  "eeef6f4fff4fc6cfcfceg22/67cf4g13/e6ef7fffdf5fdfdf7ff7g113/7ffffd7fffff7ff7fffffffffefe",
  "ffdff5fdfffdg27/efcff7ef6g17/7fdg17/5g23/5dffffdfdfff5dg10/7fffffdg30/dffffdfdfff7fdg1",
  "0/7fffff7df5fffffffeeefef64ff4ffecfcf64g10/7fff7fffff7fffcf5ff4cfcfffffffe6ef6fffdffff",
  "fdf7fffffff6fffff77g18/ef6ff7ffff7fef6f67g10/7fff7fffffff67efff77ff6fffffffefef6g11/7f",
  "77ffff7fffff7fffff5ddf7g25/7eg16/7fff7fffffff5cdf4g14/dffdfdfff7f7fffffe6ffffdfffff7ff",
  "f7fffffffeeg10/66ffeg19/55ffff64ffff54ffefffffffe6ff6g11/7ff7ffff76ffff57ffff55ff5ffff",
  "ffffeef6ff4ff4ff6ef4f55g14/7f55ff5ff7ff7f55efcffffffff6ef6fffff5fffffff75g113/effff5ff",
  "fff5dg11/eef6ffcffcffeefef5g17/7ffffffcefdf5dg17/dg22/77ffff7fff7g11/7f55ff5fffffff55g",
  "16/7fffff77ff7fdg21/dfffff7f75g10/57ffff5g11/eeffffc4ffff47ffff44g10/7g11/efffffdeg10/",
  "e6g17/5ffff7effffd7fffffddg10/eef7f64ff6f47cf6f55g10/7fffff55ff7ff4ef6g13/e7ef7fffffff",
  "dfff7fffffff"]

/-- Packed bitset 17 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask17 : Nat := sunMask% [
  "g26/eg47/cfffffffffefffffffdg118/dg10/dg35/dg42/eefffffdfffffdg118/eg71/eg110/efffffff",
  "ffefeg20/efffff7ffffdfdfdg13/dg11/ceg41/6efffffdfffdg120/7g11/7g12/efeg45/efeg37/dg23/",
  "dg29/dg35/dfdg16/7ffffffdfdfffffffefefeff7g41/5cfcg15/dfffffdg85/eg45/dg57/dfffdg32/6f",
  "fffdg53/d5g10/dfffefffffffe6g23/6fffff7fffff5ffdg11/eff7g11/5g17/dffdffffffff7efcfffff",
  "fff6efefffffdffffffffdg113/effffdfffffddg12/effffeffefffffffdg29/ddg17/dg23/7g22/d7g10",
  "/d5g50/dffffffffdg113/effffd7fffffddg16/6g10/d7g16/d5g23/7g22/"]

/-- Packed bitset 18 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask18 : Nat := sunMask% [
  "7fffff7g59/7fffffffdg33/7g11/7g17/dg23/7g48/dg29/efffffeffeg49/eeefffffdg257/efeg47/ef",
  "ffffffffeg28/7ffff5fdfdg13/cg35/6fcfdg14/7efffffdfffdfdg118/7g11/7g12/eg41/efffffeg39/",
  "7g47/7g41/dfdfff7g12/7fffff7dfdfffffffeeefeff7g36/cfdff4cfcg11/efffdfffffdg15/7g24/7g2",
  "2/7g11/67g40/7g11/7dg58/7effeg19/dfffff7g29/eeg40/64ffff5fffeffffffff6ffeg31/d5g12/eff",
  "ff7g35/7fffff5eg10/6eg15/7dg113/effff7fffff5dg17/effeg33/efff5dg17/dg22/77ffff7g17/57g",
  "35/7ffffdg29/7g12/7g77/7g17/dfffffefffff7fffffddg10/eefffeeg54/eg21/"]

/-- Packed bitset 19 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask19 : Nat := sunMask% [
  "f0b474ff7f37f330f8f13004f2fca8fabffffff111f33ffff131f3f33ffffff240f03d40f0fffffff400fa",
  "3f00f130f1f2309ff8f64464f2f42f133733322722322f22fe24721ffffff7957d1ff4667337ff1ffffffa",
  "242f1f24b31ffffff2442212242112f4a21394381000ac1092aff115bd1666ee7101aeff20ae3ffffff111",
  "fd1ff1ac1933bd1444ec5644eff5f8ae1ffffff000ae100cadf0f4af1ffffff01aa03ffffff115bf3002a2",
  "3180a3f668a2fffffff111f13fffafb13fb336c5e47e88a8b500e03ffffff880ef34f4e571ffa234f4fd70",
  "002010f02ff115311000221ffffff5ff331ffffff111731ff82111fff11cdcecdf0020f544ef5ffffff011",
  "2210002112f2a234d4fc5ffffff0902f93b73334802f108862f4a0225ffffff19171fff02411f3b134cfec",
  "56c464f581a21ffffffc98aa90f02110f0a21f953854e4e4d0303ff1b53198f8a8902222fcaaaa9ffffff1",
  "31719ff0229133b9946464d220a09574e4dffffff4f022946c6fd0f0a2fab37abff0b45410af13f7b33414",
  "a11010f2f4f0a21ffffff11bf1bff0a01133f11454ef7372a235f0a41ffffff810e21010a119f0a21f90b8",
  "1c4664dc5f7f7f77777c46ec5f4e6efceeefdffffffd57f55ff6667g12/ef66cdff6f67ffffffc466f5c4f",
  "f55ffffffcd67c5018ff11f82f191d3f1ffffff0092ff4f82f1ffffff1197f3ffc2f113bbf3cefefdfffff",
  "fd88effffffff008fffffffff0f8aff1983f1ffffff7777fff5575d6f56fd67ce6f67667dfffffffddfddf",
  "f464dffffff6ffe4d67464df54e4dffffffedceed7dd75d6f4e6f6f47cd2ff2232ff2f333f3332ff22322f",
  "62f62f2f3g15/2a337fb73ffffff22f223fffa23g18/affaab2ff3a34cf6451102f355575511531100022f",
  "420231ffffff999f99ff0229133bf3464665a88a895f4f01fffffff002f1ffffff1f1b312b23a3002f0901",
  "a2f959771d00a2f90026afd33339ffffff55775dff22091b3b5b4467fdffffff5f2a29ffffff00f229ffff",
  "ff0f2a29f923890003490f8af9115f5900024900826fc20269ffffff11f75bff424913bb5bddffdd201259",
  "530ac9fffffff002e9110659ffffff0d03c9g108/c446454d4ff555ff554f4efd54466f464665ffffff555",
  "755ff4645577fd5f446476466f5554e4dg12/444655cfceedffffff888a8f3103f13f733300f28101f22f4",
  "20221ffffff111711ff0209fbbb99464645a00201548a01ffffff0002210002910f8a21092381f193f1f19",
  "3f1f9dbf1ff93f1f193fff393f1fffffff19ff1ff9ff1f3bbf3fdd7f5f193f1f1fbfffffffff197f1f197f",
  "5ff9bf1f993f5c4f6558132f1f9531181fa91a2023fc20379ffffffd3171fff0211933b11c4465ffffffff",
  "0faffffffff800635802219ffffff99f391"]

/-- Packed bitset 20 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask20 : Nat := sunMask% [
  "f03474ff7f37f330f0f13004f2fca8fabffffff111f33ffff131f3f33ffffff240f03540f0fffffff000f2",
  "3f00f130f1f2309ff8f64464f2f42f133733322722322f22f624721ffffff315751ff4667337ff1ffffff2",
  "242f1f24b31ffffff2442212242112f4a21394381000ac1012aff115bd1666ee7101aeff20ae3ffffff111",
  "fd1ff1ac1133bd1444ec5644eff5f0ae1ffffff000ae1004adf0f4af1ffffff012a03ffffff115bf3002a2",
  "3100a3f620a2fffffff111f13fffaf313fb33645e47a88a8b500e03ffffff000ef34f4e571ffa234f4fd70",
  "002010f02ff115311000221ffffff5ff331ffffff111731ff02111fff11cdcecdf0020f544ef5ffffff011",
  "2210002112f2a234d4fc5ffffff0902f13b73330802f108062f4a0225ffffff19171fff02411b3b134cf64",
  "56c4647581a21ffffff898aa90f02110f0a21f9538546464d0303ff1353198f8a8902222fcaaaa9ffffff1",
  "31719ff0229133b1946464d220209574e4dffffff0f02294646fd0f0a2f2b37abff0b45010af13f7b33014",
  "a11010f2f4f0a21ffffff113f13ff0a01133f11454ef7372a235f0a41ffffff010e21010a111f0a21f90b8",
  "1c46645c5f7f7f77777c46645f4666fceeefdffffffd57755ff6667g12/ef6645ff6f67ffffffc466f5c4f",
  "f55ffffffcd67c5018ff11f82f111d3f1ffffff0092ff4f82f1ffffff1197f3ffc2f113bbf3cefefdfffff",
  "fd88effffffff008fffffffff0f8aff1983f1ffffff7777fff5575d6f56fd67466f67667dfffffffddfddf",
  "f464dffffff6ff64d67464d754e4dffffffedceed75575d6f4e6f6f47cd2ff2232ff2f333f3332ff22322f",
  "62f62f2f3g15/22333fb73ffffff22f223fffa23g18/affaab2ff3a344f6451102f355575511531100022f",
  "420231ffffff999f99ff0221133bf3464665a88a895f4f01fffffff002f1ffffff1f1b312b23a3002f0901",
  "22f911771d0022f900262f533339ffffff55775dff2209133b5b4467fdffffff5f2a29ffffff00f229ffff",
  "ff0f2a29f923890003490f02f9115f5900024900026f420269ffffff11f75bff4249133b5bddffdd201259",
  "530a49fffffff00269110659ffffff0d03c9g108/444645454ff555f7554f46f554466f464665ffffff555",
  "755ff4645577f55f446476466f5554e45g12/444655cfceedffffff888a8f3103f13f733300f20101f22f4",
  "20221ffffff111711ff0201fbbb99464645200201540a01ffffff0002210002110f0a21092381f193f1f19",
  "3f1f1d3f1ff93f1f193fff393f1fffffff19ff1ff97f1f3bbf3f5d7f5f193f1f1fbfffffffff197f1f197f",
  "5ff9bf1f993f5c4f6558132f1f1531181f211a2023fc20371ffffff93171fff0211933b11c44657fffffff",
  "0faffffffff800635802211ffffff99f391"]

/-- Packed bitset 21 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask21 : Nat := sunMask% [
  "feefff5f6fffff7fffffffff6e6fffceffeg19/df7fffffffff7fefefddg10/eefffffd7fdf4fffef5dg10",
  "/7f5fff7f7fffffffff7g29/7g13/dfffff5g11/7fff7fffff7f5g15/ddfeffdddfdffffffffefefffeffe",
  "g23/dg25/eeeeefdddfffcfcefffffffff7fefffffffff75fffffffff7ffeff66g22/7g11/efdffffeeeff",
  "ffffffee6eff7f5fffffffff7g11/7f66g20/7g23/7g17/7f7g11/7fff7f7fffef6eef7g61/7g17/7g17/7",
  "fffff7g10/efeffd7f7ff5f57dfffffff77f7ffeeffeg31/66cfcg13/ef66ff5fd7ff4f4eeffff7g16/7g1",
  "0/76g29/7g10/7efffff4eg10/6effff5fffff6efffdfffff7f6ffd5f7fff777g10/eeefcg35/efefcfff6",
  "fefffffffeffeffddg22/5ff7ffddg10/7ff7ff5g23/5g41/5fdfff5ff7fffffffff77ffff55fdfffffffe",
  "fefef67g36/cfcff54fcfffffffefefef7fdfff6f4feg10/6ff7ff6g21/7g22/7g11/67g31/eef7ff7fffe",
  "f6ff7f66ff5d57dg13/ceg35/ddfdf5f5fcfffffffff77ffffffff5f5fff7ff7fff6ffff5ffeff5fffdfff",
  "ffffff7fffd7g22/df7fdg13/5f7eeffffffffefeefffffff7f7eeffdfffff6efffdfceff555fdffffffff",
  "7e6efd7g22/5fffdfffffff76ffdff74ecffffffffe66efffdfdfffffff5dg118/5f4fff5dffdfffffff7e",
  "6fff4effeg21/7fdfffffffecefff5d5g15/5d5g21/75f7ff7ff7g11/7ff57g35/5ffdf5g14/7fffff7df5",
  "fffff5df7fffffffff5f7fffdg11/7f7g39/5fffff7g19/7fffffffffdf7fff6feffd77ffffd5fffffffff",
  "e6eeffe6g22/dg18/4feg10/6effff7g15/"]

/-- Packed bitset 22 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask22 : Nat := sunMask% [
  "ffffff7g17/7g41/7ffffffdg17/dg11/dg16/7g11/7g29/7g35/7g26/eg15/efefffeffeg49/eeeeffddd",
  "g132/6g207/efefff7f7ff5fd7dfffffff77f7ffeg35/67cfdg13/efe6ff7fdfffcfdg118/7f7fff7f7fff",
  "7f7g10/efeg39/efefffefeg37/7ff7ffddg10/7ff7g68/dfdg16/7fffff7dfdfffffffefefff77g36/cfc",
  "fffcfcg11/ef7fdfffefdfeg10/7g27/7g22/7g11/67g32/eg19/7g18/eg40/dfdfcg19/dg12/6fffffffe",
  "ff5fffdg55/5ffeeffffffffefeeg11/effdg17/5dg10/7effff7g35/7ffffffcg10/eefffffdg10/dg118",
  "/7fefff5dffdg14/effeg37/5dg16/ddg22/77f7ff7ff7g11/7ff57g35/7ffff5g48/dg11/7f7g75/dffff",
  "f6fffff7fffffddg10/6efffeeg41/cg12/eg21/"]

/-- Packed bitset 23 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask23 : Nat := sunMask% [
  "g222/dg18/efffffeg53/eefefffdfffffdg22/7g17/7g36/dg17/7fffffdg23/7g155/7g17/7g34/effff",
  "f7g59/7cfdg15/6fffdfdfffdf5g34/76g40/7efffff4g11/7fffffdg10/dfffff7g11/7g14/eg47/eg37/",
  "dfffffdg17/dg65/dfdg16/77g15/efefffe7g36/effff76fffffffffefefffffffffef7g40/7g35/7g32/",
  "eg79/dfffdg19/df5g10/6ffffdfffffdfffdfffffffff7g47/7feffffffffeffefffffffff7feffdg12/d",
  "ffff5ffdg14/7g35/7fffff74fcfffffffff6fefffdfdffffffffdg118/df5fffddffdffffffffe6fffdef",
  "feg21/7g15/dddg15/dddg22/7g22/d7g35/7g26/dfdg120/6fffff77ffffdg12/effff6g54/6g21/"]

/-- Packed bitset 24 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask24 : Nat := sunMask% [
  "g24/ef6fffefffeg33/eg15/eg11/efffeg121/dfffffdfffdg41/dg25/efefefdfffffdfdg12/eg23/eg4",
  "0/dffffffeg10/eeg202/7g36/efffff7g58/cg17/e6fffff7ffff5g35/6g29/7g11/efffff6g36/7g11/7",
  "g12/eg47/eg37/dff7ffdg14/7ffdg23/dg41/dfdg17/7g17/efefeg37/efffff6fffffffffefefeffffff",
  "fef7feg10/6g96/eg37/dg37/dg27/df5g35/7g29/7g17/7eeg10/eeg10/eeg15/dfffffffdg41/dg15/6f",
  "eg17/dg127/df5fffffffdfffffffff6fffefffeg23/dg31/dg236/effff7g77/eeg20/"]

/-- Packed bitset 25 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask25 : Nat := sunMask% [
  "ffffffff7g15/7f7g39/7g29/5g23/7g55/dg29/dg18/eg74/efefffdg307/7g23/7g12/efffff7g17/7g4",
  "0/cg17/eg11/4g35/eg41/efffffeg23/eg12/7fffff7fffff7g12/eg41/efffffeg37/7ff7ffdg83/7fff",
  "ffdg13/7fffffffdfffffffefefff7g37/efefff6fffffffffefefefffffff6f4feg10/6g50/7g11/6g33/",
  "eg81/7feg40/eff5fffdfffffffff7g45/7f7eeg11/eg11/eg15/eg17/eg47/7g147/7f6fff5fffdffffff",
  "fff6fffffffeg21/7g15/7g17/dg23/7ff7ff7ff7g14/dg41/7g23/5g127/7g77/eg21/"]

/-- Packed bitset 26 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask26 : Nat := sunMask% [
  "g119/7g23/7g10/dg12/7g11/7g23/7g19/dffffddffdfffffffff7eeffefff7ffffffdd5fdfffffffdf7f",
  "dfdcfee7fc6fffffeefffffffffeefeffdceffdf5ff7ffffffe7fefffffffff5g11/ceeffe6g11/5g16/ef",
  "5efffcdffffcfefffffffffe7effef6efffffeffef6fffff7ffffff7fffff7g28/77g14/efeeefff6ffffe",
  "feg10/7fffff77ffff7fffef6g38/7g14/66efff7ff7eefee7ffffffff7effffffffefeeefefe6f7effef7",
  "ff77fffefffff7g23/eg12/dfdfff4feffffffff6ffeffe4g17/6fefffcfffff5fffff7ffffffff7d5fff7",
  "g12/d56fffdffff7fffffff7ffffff4effdf7ff7d55ff7ffefffdf4efffffffff77fffdd4ef7fffefffdef",
  "fff7f6fffffffff7f7fffffffffdffeg14/7ffdffff6eg32/7f6fffffff7g18/dfffffdff7ffffffffddf7",
  "fffffff7fffffffff7fffff7ffdfffffdg35/dfdg16/7fffff7g12/efffe7g28/efffffff6ffff76ffffff",
  "fffefeg15/efefffeff7fffff7f7g13/7fffff6fff7g15/eg15/efff7fffeg20/eg16/7f7fff7f7ffdffff",
  "fffff7fffdg11/dfdfdg21/dfffdfffdffffffff77fffffffffdf5fffff7ff7e6g24/7ffff7g24/7ffff77",
  "g11/7effffffffe6feefffffffef7effff7fffff7g10/7ffdg11/eff7g11/5ffdfff5fdfffffdffdffdffe",
  "fffff74fdg14/dcfdffffffffd6g112/66fffddfffffdffdfffffffd46effc6ffefffffffd5dfffff4eeff",
  "f7fd7f66ef7fcffffd5dfdg13/cc4ff7g229/efef7fdfffffdg12/eefffeg12/5fdfffffffff7ff7fefedf",
  "fffffffdg17/c6edg13/"]

/-- Packed bitset 27 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask27 : Nat := sunMask% [
  "g228/dfffdfffffffff7ffffeg53/eefefffdfffdf5g22/7g12/efffe6g28/effffffcfffffcg11/eg86/e",
  "g21/7g11/7g83/7g34/eg48/6feffffffffeffefffeg17/6fefffdfffff5g34/76g23/5g17/efffff4g11/",
  "7ffffddg10/dfffff7g11/7g14/eg23/eg61/dfffffdg47/dg35/dfdg35/efffe7g28/efffffffeffff76f",
  "ffffffffefeg46/7fffff6g35/eg66/7fffdg41/dfffdfffffffff7g22/7g24/7ffff7g29/7g12/7g10/ef",
  "fefffffffff7g22/7ffdg14/7g18/5g10/dffdffffffff74fdg15/dfdffffffffdg113/effffdffffffdg1",
  "1/e6fffdeffeg15/4fefff7ffffe6ffffcffffdddg15/dddg232/eg29/eg29/effdg29/dg13/"]

/-- Packed bitset 28 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask28 : Nat := sunMask% [
  "g154/dg73/dfffdg11/eg13/df5fdfffffffff7fffdg24/effefffdfffdf5g22/7g11/ceffff6g11/5g29/",
  "cg11/effffff7g11/7g65/eg10/eg84/6g23/7g13/eg15/7ffffeg42/dfffff6feffffffff7g24/7fefffd",
  "fffff5fffff7fffffffffdg23/dg19/eg21/df5g10/77fffddg29/7g11/dffeg17/dfffffeg32/7g120/dg",
  "39/e7g28/eg12/76fffffffffeg23/eg95/eg41/dg11/dfdg27/dg35/e7g24/7g29/7ffff7g12/7fffffff",
  "ffe6g10/ef7fffff7g544/eg29/eg12/5g47/7g15/"]

/-- Packed bitset 29 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask29 : Nat := sunMask% [
  "g228/dfffdfffffffff7feffeg24/7g11/7fffffeg10/effefffffffdf5g34/eeffffeg30/dffffdfffffc",
  "g11/eg82/efefeffffffffeg28/eg55/6fffffffffeeffefffffffff7fffffffffefffefeg18/eg48/4g10",
  "/effefff7g19/efffffffff5g59/6g23/7g275/efffeg29/eg13/6fffffffffeg161/dg41/dg61/7g29/7f",
  "ffff7g11/7g10/effefffffffff7g575/effffeg29/effdg26/effdg13/"]

/-- Packed bitset 30 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask30 : Nat := sunMask% [
  "g228/ddffdg10/eeffeg22/dfffdffffffffeefffffeefffffffffeefefffffffdfdg10/7feg21/eeefff6",
  "g36/dffffefefffffffffefeg122/eg79/7g18/7g11/7fffeg48/5g16/e4g17/efefffffffff5g35/6g23/",
  "5fffff7g11/efffff6g34/7f7g11/7g12/eg58/7g35/7g11/7g70/dg35/efffe7g36/6ffff76fffffffffe",
  "feg24/7g27/6g35/eg66/7fffdg37/dfffdfffdg19/df5g10/6g24/7ffff7g24/7g17/7efffffffffefeef",
  "ffffffff7eg551/eg22/eefffeg41/dg20/dg13/"]

/-- Packed bitset 31 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask31 : Nat := sunMask% [
  "ff6feg13/efefffff6fffefffeg33/6g15/efefefffffffeg14/7g23/7g43/dg29/dg18/dfffddg32/dfdg",
  "15/cfffffeeffffffffefefeffffedfdfdffdffffffffeeg16/6fffffeeg34/7effffcffffffeg10/effff",
  "ffeg17/7g11/7ffcff6edffffffdffffdg18/dfffddcffecdfffffffffeg11/eefdfffdfeffeffdfffdg16",
  "/7ffcfc6fdg10/edg24/cffecfffffffff7eg11/eefcff6dfcf5effffffcg21/cfedg32/7fffffffefff4f",
  "fdffeg11/e7effff7ffff5g27/cf4ffdef6fefcfffedg14/dfffff7ffddf7fffffefffff7g15/cfffffdfd",
  "ffdffffeg136/7g46/eg59/efefeg32/eefff6fffff6fffffffffefeeeffff7g17/eg11/7g14/eg95/dfff",
  "ddff7fffdffffdg32/dffdg24/df5ffdffffffffefeg10/7ffffefffff77g28/7fffff77g10/6eg11/6eg1",
  "0/effffffeg544/6g11/7ffffffdfff7g31/ddfff6dg28/6dg13/"]

/-- Packed bitset 32 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask32 : Nat := sunMask% [
  "ff7g23/6fffffffeg33/eg42/7g23/7g191/eg22/eeg40/dg135/effeg23/7g58/7g15/dff7dfdf5g77/4g",
  "17/e7g10/5g35/6g29/7g11/efffff7g168/7g106/efffeg37/6fffff6g11/eefffff7g17/eg134/dg37/d",
  "g27/df5g24/7g10/77g28/7g17/6eg11/6g11/eg551/eg22/7g66/edg13/"]

/-- Packed bitset 33 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask33 : Nat := sunMask% [
  "g111/7g116/dfffdg57/eeg12/effffeffdfdg11/eeg16/eg42/effffdffffffeg17/eg32/efffeg37/eff",
  "eeg10/eg50/dfdg39/dfffdfffffffff7g15/dfffdfdg31/cg43/efff5g19/efffffffff5g27/cfcffffff",
  "fffcg25/7fffdf7g11/7g15/cg263/eg32/eg10/6g12/eg23/eg11/7g110/dfffdfffffffdg37/dg27/df5",
  "g24/7g40/7fffff77g10/7eg11/6eg10/eg551/eg18/dg40/edg28/eg14/"]

/-- Packed bitset 34 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask34 : Nat := sunMask% [
  "ff7g176/dg29/dg116/eeg64/dg97/ddg15/eg11/effffffdfeffeffffffdg21/dffdg70/dfff5fffffffd",
  "g21/dffdg44/5ffdffeg23/5g27/dfdfffffffffcg25/7g17/7g15/cfffffdfdg299/6g12/eg35/7g110/d",
  "fffddffffffdg37/dffdg24/df5ffdg21/7g40/7g17/7eg23/eg551/7g18/dg70/7g14/"]

/-- Packed bitset 35 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask35 : Nat := sunMask% [
  "ff7g27/efffeg33/7g17/efffffffffeg82/dg29/dg116/eeg16/7g183/effeg23/7fffff7fdg50/7g18/7",
  "dfff5fffffffdg57/7g11/4fffffeg11/effffff7ffff5g27/df7fffffffffcg25/7g11/efffff7g15/cff",
  "fffdfdg293/6fffff6g11/eg36/7g14/eg95/dfffddffffffdg37/dffdg24/dfdffdg10/eg10/7g40/7g17",
  "/7eg23/eg551/6g11/7ffffffdg70/6g14/"]

/-- Packed bitset 36 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask36 : Nat := sunMask% [
  "ffbfbb6f7fffffff3f3fbf3b6f6fffefafabg18/3fff3bffffff7f6fffffbf3fffffffeg11/2fff2bbfffb",
  "fffe6ff2ff2fd3g11/7ff7fffff7fbg30/efcffdffebffffffffbffffffff6ffffdff9g116/aafbg14/3ff",
  "bfffeffffaag25/bg14/ag11/ag39/9ff73bffffffdff33bg18/9fff1bg30/cfff1fafff3bdfffdg19/5fb",
  "ff97fff7fdfdffdg36/7f7f3fffffffff9fbddfff1f1f1fbbffffddfffeefffb3g12/9fffffffffeaag21/",
  "7bg10/4fefff6fefffffffff8ffffff6ffff4fafffffbfffffffffbff9g11/9ffefffffbffbg20/bffdfff",
  "fffffefffffag11/bffdffffffffaff9fffffdfff7effff7fffff77fffffddffffeg41/efffff6g17/5g12",
  "/dffbffb1f93f99ffbg11/7ff5f9bg20/5g29/9f9fffffffff3fbfff9ffffbffffffff7ffffff75fffffff",
  "ffee6f6fee7g31/7f6f6fff6e7fffffffefcfeffff75f6fff6g10/2fbg24/eff6g20/7fff7bffffff6fff6",
  "g29/ebfffffffff7eg13/5f7f5dffffffcfeefdg32/dffd7fff6fffffffffdfffffffff5f5ffdg10/af9fb",
  "2ff5ff75f9fbfffff77ffdf333g19/df7f5g13/7f3aafffffff9fff2fffffffffafaffffb9fffffff8f9af",
  "bdfffff9ffffbefeeffdf9ffbg18/bfbbfbffffffefdffffffbg14/dffeffffffff9ffffbg114/4f5ffd5f",
  "ff5ffffffdff6fff6f6f6g19/5fffddg12/7g17/cg19/aaefff1bf93ffbff3fffd9effe6f4f4e6dg20/bbd",
  "9ffffffef4fed7fee6fffffff8f8f6dfffedfffffffbffbfbg111/6ffff33fffff33fffff9fff7f7fff037",
  "g40/ag10/cffffff61g10/b9b"]

/-- Packed bitset 37 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask37 : Nat := sunMask% [
  "ffffffff7g17/6g41/6g31/eg75/dffdg26/dffdg365/dg38/7g23/5fffffffddfffeeffff7g12/dg10/ee",
  "g33/4fefffefefffffffffeffffff6ffff6feg30/dffeg32/dffffffffefffffeg23/effdfffffdfff7fff",
  "ff7g13/dffffeg41/eg36/dfffffffff7g106/7fffffffdfffffffffeg41/6fefff6g18/7ffffffeg10/6g",
  "29/6g36/eg29/eg11/eg18/dfffffffffefdg32/dffdffffeg21/5ffdg10/effffeffffffdfffffffff7g3",
  "1/dg15/7eeg11/efffffffffefefffffdg10/eg16/eeg204/dffffffdff6fffffffeg23/ddg51/eeg17/dd",
  "fffeeffffeedg34/edfffeg12/effffeg230/"]

/-- Packed bitset 38 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask38 : Nat := sunMask% [
  "g24/ef6fffefffeg33/eg15/eg11/efffeg75/dg29/dg120/eg23/eg58/eg117/eg85/7g15/dfffdfdf5ff",
  "fffffdffffeg64/4fffffefefffffffffeffffff6ffff5g35/eg41/efffffeg36/7eg10/7g12/eg47/eg58",
  "/7g95/7g10/efefeg37/6fffff6fffffffffefeffffff7ffefffeg10/6g26/eg69/eg37/dg37/dg27/df5g",
  "13/eg21/7g29/7g17/7eeg23/eg235/dfffdfffffffff6fffefffeg23/dg31/cg236/eg22/7g59/effffff",
  "eg14/"]

/-- Packed bitset 39 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask39 : Nat := sunMask% [
  "g34/eg33/6g31/eg10/7g64/dffdg26/dffdg116/eeg16/7g65/eg75/dfffdg31/dfffdfefffffdfffdg19",
  "/dffffdg11/dg38/7g21/df5fffffffdfffffeg17/dg11/eg33/4fffffeg11/effffff6ffff6g68/dfffff",
  "fffefffffeg23/effdg290/6fffff6g36/6g26/eg69/eg11/eg13/dfffddffffffcffffdg32/dffdg24/df",
  "dffdg10/eg51/7g17/7eg22/efeg235/dfffdg13/efffeg23/ddg30/eg255/dg70/7dg13/"]

/-- Packed bitset 40 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask40 : Nat := sunMask% [
  "ffffbbff7fffffffbfffffbbg34/bbffffffff6g31/bfffffbffffefffffeg25/bg32/cffdffeg18/effff",
  "dff9g245/bg11/bg22/dg35/bfffffbbffffdg33/dffdg38/7g23/1fbfffffddg22/9fffffffffeeg34/4f",
  "ffffeg11/8ffffff6ffff6fbfffffbfffffffffbg23/bg26/dffffffffefffffeg11/bffdffffffffaff9f",
  "ffffdg224/7fffffffdg15/eeg34/6fffff6eg17/7g19/bg95/bfffffffff7g19/dffffffffeefdg32/dff",
  "dg26/dffdg10/bg69/7eg22/afbfffffbg10/eg13/bg11/bg71/bg124/dffffffdffffffff7g25/ddg50/a",
  "eg29/eg25/bffffffffefffffeeg10/effffffeg13/bg116/3fffffffbfffff9fffffffff17g52/dffffff",
  "7bg12/b"]

/-- Packed bitset 41 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask41 : Nat := sunMask% [
  "533f13f37ffb773f3f5f3f11557f75ffffff7fbf1951ff11ffffff5f7f55ffffff7f3f7779bff1f33f7fff",
  "ffffd13f31553f19d9ff99464cf7ffffff773fff5034f04444ffdf15f35315f3f1f4f1ffffffcafff8ffff",
  "ff6104f4c804f0f337ff40f4f2c004f04f0ff0ebfefaca8c8bf226aa55151f5264005555fd404400533511",
  "c1f400ffffff520480g24/444454c00420404ff8cdfc88g115/666ffd5151fd02502ffffffd00412db9d9b",
  "g37/6273fc00402c10f22c40f02f9fd9b420f12722fbf555ffff02f15444f74444ff4531f9141ff50fffff",
  "f721f10ffffff610f54480f10f22f3f410ff0cc4f7f680f1fe9ff98cafc9f7226ff5d151f52241fccecff6",
  "f263fdb9d9f49f45fffffff46441fffffff61045f48047ff2273fcf04ffe204ff4f0f1febfebffaa5f372a",
  "7fa55f7ff56e4f4c4e4f441a4f053b5f141f4f0ffffffc2b4f1ffffff73a6f64ca4f0f2a7ff41a4f0cfa4f",
  "140aff0cdfcf84245167267ae57571f506504fccdeccadd8c53d595g24/7f676e6c4504g12/c04524404f1",
  "fc9fd8c53f51373f7bbddfd9fdff55155ff75f3f73357f511d9fd9dffffff53f511ffffff71f555fffffff",
  "bffbfffffffd1ffbf51ff11dffd994f0f42f337bbd51f1ff02524c44574544d4453151141f50fffffff4a0",
  "d00ffffffe98dcc4a0502ffffff4f0520d195f1400f02f9fdf8c2f402g12/50fff0f4f46644f6f453f5114",
  "df444ffffff42fc01ffffff61f444fffffff3f73f4ff410c0f4a0f8ff88cbfc8f432502ffffff55951f512",
  "ff0fffffff1f480dbfd99f1f401ffffff43040fffffff610654c90400fff7bfffffffd99db9410f80fffff",
  "f53fd1ff22eaf5f5d5f50ae0f544c6fffffff53fd1f41fc0fffffff464c4g13/480c0ffa2f3f408c0fc00d",
  "2f400f0fc9fc8fcf85f2ffeffe5595ff5065f04745f540f5f47315f141f5f0ffffff4205f0ffffff6105fe",
  "480ff0f637ff4005f1c005f040fff0c9fdfae2263ff226aad5555ff03400c44464d5575dd71511e1fc00ff",
  "ffffe22622ffffffe1f444cc46f4f22fffc00c00c00428c88f88c9fc88ffffff776fee55fd5ffceccc5444",
  "74766e6677777755f4c4ffffff575555ffffffffcccc5c54f4f667ffffffffd44464ffffffddfcec531513",
  "7337bb7535ff506480444464c98c885ff51145f40fffffffff0600ffffff610444480400f2673f444444f0",
  "0424400f00e9fc88f2f42272f6aa55ff1f5ff400fcfcec40f60057f51161f400fffffff2f622ffffff61f4",
  "4448f408ffffbf62fe22c4f4644fff08f9fcecc20442f227bed5151ff0b402c4c466c20412d315f3c1f402",
  "g19/744c6c80482f2273fcf4466ef042af04f02c9fc8a"]

/-- Packed bitset 42 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask42 : Nat := sunMask% [
  "533f13737ffb773f3f5f3f11557f75ffffff7f3f1951ff11ffffff5f7f55ffffff7f3f77793ff1f33f7fff",
  "ffffd13f31553f19d9ff994644f7ffffff773fff5034f04444ff5f15f35315f3f1f4f1ffffffcafff8ffff",
  "ff6104f44804f0f337ff40f4f2c004f04f0ff0ebfefaca8c8bf226aa55151f5264005555fd404400533511",
  "41f400ffffff520480g24/444454c00420404ff8cdfc88g115/666ffd5151fd02502ffffffd00412db9d9b",
  "g37/6273fc00402c10f22c40f02f9fd9b420f12722fbf555ffff02f15444f74444ff4531f9141ff50fffff",
  "f721f10ffffff610f54480f10f22f3f410ff0c44f7f600f1fe9ff98cafc9f7226ff55151f52241fccecff6",
  "f263fdb9d9f41f45fffffff46441fffffff61045f48047ff2273f4f04ffe204ff4f0f1febfebff2a5f372a",
  "7fa55f7ff56e4f444e4f441a4f053b5f141f4f0ffffff42b4f1ffffff73a6f64ca4f0f2a7ff41a4f0cfa4f",
  "140aff0cdfcf84245167267ae57571f506504fccdeccadd8c535595g24/7f676e6c4504g12/c04524404f1",
  "fc9fd8c53f51373f7bbddfd9f5ff55155ff7573f73357f511d9fd9dffffff53f511ffffff71f555fffffff",
  "bffbfffffffd1ffbf51ff11dffd994f0f42f337bb551f1ff0252444457454454453151141f50fffffff420",
  "500ffffffe98dcc4a0502ffffff4f0520d115f1400f02f9fdf842f402g12/50fff0f4f46644f6f453f5114",
  "5f444ffffff42f401ffffff61f444fffffff3f73f4ff410c0f4a0f8ff88cbfc8f432502ffffff55151f512",
  "ff0fffffff1f480dbfd99f1f401ffffff43040fffffff610654490400fff7bfffffffd99db9410f80fffff",
  "f53fd1f722eaf5f5d5f502e0f544c6fffffff53fd1f41fc0fffffff464c4g13/480c0ff22f3f400c0fc00d",
  "2f400f0fc9fc8f4f05f2ffeffe5515ff5065f04745f540f5f47315f141f5f0ffffff4205f0ffffff6105fe",
  "480ff0f637ff4005f1c005f040fff0c9fdfae2263ff226aad5555ff03400c44464d5575dd71511e1f400ff",
  "ffffe22622ffffffe1f444cc46f4f22fffc00c00c00428c88f88c9fc88ffffff776fee55f55ffceccc5444",
  "7476666677777755f4c4ffffff575555ffffffffcccc5c54f4f667ffffffffd44464ffffffddfcec531513",
  "7337bb7535ff506480444464c98c885ff51145f40fffffffff0600ffffff610444480400f2673f444444f0",
  "0424400f00e9fc88f2f42272f6aa55ff1f5ff400fcfcec40f60057f51161f400fffffff2f622ffffff61f4",
  "4448f408ffffbf62fe22c4f4644fff08f9fcecc20442f227bed5151ff03402c44466c20412d315f3c1f402",
  "g19/744c6c80482f2273fcf4466ef042af04f02c9fc8a"]

/-- Packed bitset 43 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask43 : Nat := sunMask% [
  "ffff7fffffffffbfffffff19fffff5ffffffffbff9g26/bfffffbffbffbg13/3fffff9ffffffdg21/dfdg1",
  "4/ddg28/dffffffefeg262/bffffff3g14/bffbg38/bfffffbfbbg22/7g17/bg18/bg35/bg11/bg10/bfff",
  "ffbg220/7fffff7ffffd7fffffdfffffdg10/dg29/efffffeg18/dffffdffffffdfffff7fffff7fffffd9f",
  "fff7f3fffff5fff7bffff5d9g27/dddg22/bg11/bbffffffffbffbffff1fffffbdfffffdffff5fff9f5bg2",
  "6/9fddffbfbbg11/9fffff9ffff9bg10/eg18/1fffff6fffff7ffff55g46/9g11/89ffff9ffff76g10/71g",
  "23/d9g26/befcfffeeafff7g12/b9ffffccg28/7g52/eag23/affffdag15/b7fffffff1ffeff5fff7f7g32",
  "/bfffffeffeffbfffffbff9g17/affff7fffb6fafffffffff5f9fffff4fff75g34/cccfffefeffffffff9f",
  "99fffd3fffdfaeffff88g22/ddffffffffee67ffff77g26/ccccfffffffff7g11/d7g10/decg111/76ffff",
  "6feg21/6fffff5dg28/ecffffeaag11/7fffd7dffff88fffdecg108/"]

/-- Packed bitset 44 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask44 : Nat := sunMask% [
  "g29/7g99/dg17/dg322/bg47/bfbg467/bffffff3fffff7fffffffffdg54/bg11/bbg16/7g12/dg10/5g27",
  "/bg20/dg10/dg30/3fffff7g10/5g47/9g12/9ffff9g17/3g23/dg28/eg24/bfffffcg82/eg24/afffffag",
  "15/bffffffff3fffff5g38/bfffffeg11/bffdg17/ag21/dfbg45/dccfffefeffffffffbf9dfffdbfffffa",
  "effff88g40/7g27/efddg35/cg147/ddg29/cfffffaag11/7ffff7fffff88fffdecg108/"]

/-- Packed bitset 45 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask45 : Nat := sunMask% [
  "g14/bffffffff9g14/bff9g26/bfffffbffbg22/bg28/dg17/dg35/efeg269/3g14/bffbg44/bffbg22/7g",
  "36/bg35/bg22/bg244/dg52/eg18/dg11/dg25/3g16/dg66/bg16/5ffffffdg10/5fffff5g29/ddg17/dff",
  "fffdffffdg11/eg18/1fffffeg10/57g46/9g11/99g10/6g11/1g23/ddg27/efefffeeeg16/bdffffccg81",
  "/ebg23/affffdg16/bffffffff1ffeg41/bfffffeffeffffffffbff9g17/bg23/bfffffeffff7g34/efeff",
  "fefeffffffffbffbffffbfffffaefffffbg23/dg11/7ffff77g26/efdcg35/dg147/ddg28/edffffebag11",
  "/7g10/d8fffdfdg108/"]

/-- Packed bitset 46 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask46 : Nat := sunMask% [
  "g14/bfffffff3bg14/bffbg32/bfffffbg13/3fffffbg28/dfdg14/ddg28/dffffffeg360/7g322/7g17/d",
  "fffffdg10/dg59/dffffffdg71/dfdg35/bffffffffbffbg11/dg10/5g33/dfddffbfbg12/9fffff9ffffd",
  "g30/9g16/5dg59/9ffff9ffff7g36/ddg27/efdfffeg24/ddg28/7g52/eg24/bffffdbg24/9ffeffffff7g",
  "40/eg11/bff9g17/bffff7g18/bg10/7g34/efffffeg10/bffbffffbfffffbfffffbbg22/ddg10/7fffff7",
  "g27/eg25/7g12/dg111/77ffffeg23/6ffffffdg28/effffffbg16/dfdffffd9fffffdg108/"]

/-- Packed bitset 47 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask47 : Nat := sunMask% [
  "g22/3bg17/bg35/bg16/3fffffbg28/dfdg15/dg322/bg47/bg492/dg29/dg37/bffffffffbg67/bg23/dg",
  "30/1g16/5g47/9g12/9ffff9g41/dg28/eg30/dg29/7g52/eg24/bfffffbg24/9g50/eg32/bg23/9g46/dd",
  "g14/bfffffff3fffffbfffff99g23/dg17/7g26/eeg35/dfdg117/eg30/dg28/effffffbbg11/7fffd7dff",
  "ff99fffffdg108/"]

/-- Packed bitset 48 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask48 : Nat := sunMask% [
  "fbbf7bfbffff7fffffffff9b7g11/7fbffbg24/7fff7ffdbffbg13/9bf3b5fff1fd9ff9ff6eeffffffff77",
  "fffff8fef977efffdffffb539ffbg24/6f8ffffa8ef9ffffff6afffbf3bffb7fdffdfbfffbfffffffffeff",
  "fffffffeeecdfffffffefecfdfffddg42/eeefffdddffdfeeg125/eefffffffffbefabfffffffbffbbfbbf",
  "fbg43/bbffbg19/bbf7b7bffff7ffffffbffff7fff7f7fffff7fbg27/7bff7ffbbf3bfffffffbbffbffff7",
  "f7bff7g10/eff7ff6ff5fd71fffee9fefeeff6ff63fdf9g27/6f8f5f4fc67fffffffefafffff9fff4fcf1f",
  "ffffbg110/2e77f77f7ff77f77ff8ff9dfeefffdaff9ddbdfddg24/7fefff7ee73g13/d1df3d51df1fddff",
  "bdf3ff7b7ff7fbddff9fffffff77ff7ff7f73bdfffd9g24/77ff7g36/bfffffff7fffff5df5ffcefedeeef",
  "ff56ff4ddfdfddg24/edcfcd5edfcfffffff6fefefd5dffd44cf4ffffffdfbf6eg18/9fff66fc7f6fd5ff7",
  "59g24/61ff4dg18/d1ffbffdff89dbff9ffba7ebfffffffdf71ffdeff9fffffffbfe99fbffd9g25/baffff",
  "bd609g13/99fb9f9ff8dfffffff3ff7fffffff5fff5fffffff76ff7fffffff73ff7g31/5ffeafffffff76f",
  "fefffff7f51ff2fd9ff9fffaffbffefff55dffff8eff977e7ff53f7fdfbg28/738fffffcffdffffff72aff",
  "bd3dff951fff9ddfffbf2bf7ffbbefbfffffffbffbbe6f67ff7f77ff7b77bg24/efff7feef6ffffffffe3b",
  "febf3bfbbeaffebfbffbbffffff7fffff5dff5fffeffdffffff7eff6f7g31/efcd5ddffdg12/dddf7fffff",
  "fffdfffdg109/af6fbf3f6fbf5fffffffffbfefefffef6fdf7f7fdg29/dfafefffffffff2fffff5fffdfff",
  "ff9fdfffdf2ef6ff3bffffddf3ff9ff8be6ef6fcaff1bd39ffbg25/7efcff88f8bffffffefefeffffffff8",
  "cf8fd9ff9f"]

/-- Packed bitset 49 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask49 : Nat := sunMask% [
  "ffff7g19/7g45/7g23/7g39/efffffffff5fdg29/dffffffeg360/7f7g17/7fff7fffffff7g33/7g23/7g2",
  "2/7ffdfdf5fffffffffeefffff67fdfdg29/df5fffeeffffffffeg11/dfdg119/e7fffff7g26/dg31/efff",
  "ffeg21/dg35/7ffffffff7ffffffddg80/df5g17/5fffdfdg27/dfddg23/dffdg37/7fffffff5fff5g30/d",
  "g29/ddffffffff7g12/5g58/eg16/dffdfffffdg30/7fff7g46/eg18/7fdg13/eg23/eg47/eg27/dg29/ef",
  "fefffff77g35/7ffffeffffffffeg91/efddg35/dg117/7g23/6fffff7g31/dfffeg25/dfffffdg108/"]

/-- Packed bitset 50 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask50 : Nat := sunMask% [
  "g24/7g41/7g24/dg11/dg16/7g17/dfffff5fdg27/7fdg29/dffdg441/efffff6ff5fd7dfffffffefeeff6",
  "ff6ffdfdg27/6fcfdf7fe6ffffffffefefffffdfffdfdg118/7f7fff7f7fff7f7g14/dffffddg31/efffff",
  "e7g14/ddfffdg18/7ff7ffddg10/7ffffffff7g81/7fffff7dfdfffffffeeefff76ffcdffdfdg27/cfcdfe",
  "ffeg11/efffdffdffdffffffffdfffeg27/7ffff7ff7g26/67ffeg40/7fffffffffdf7g59/eeg14/ddffdf",
  "ffffdg18/5fffdffffffffeg10/77g34/7ffeeffffffff6ffefffffffdffffffdffffffeg23/e7ffdff7fd",
  "g30/7fffffffeg15/dffffdffffffdg119/7fffff7g18/effeg33/efcd7g17/ddg137/5g13/efffff7fdf7",
  "g33/dfffefffffffff7g15/dfdfffdf6fffff7fffffddg10/eefffeeffffd7dg34/eefffffffffefeg21/"]

/-- Packed bitset 51 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask51 : Nat := sunMask% [
  "g22/dg83/dg39/dg29/dg29/dffdg15/eg23/edfffffdg45/eg11/eg342/7ffffdfdfffffdfffeefffff6f",
  "fffdg29/cfffffeeg10/eg11/cg120/7fffff7g13/dffefffffffdfffffdg27/efffffeg32/dfffffffff7",
  "g112/dfdffffffdffefffffffddffdfdg27/cffdg26/dffffffffdg111/7g19/dfffffffffeddg39/eg25/",
  "dg22/dg58/eg30/dfffffffffefffffdg11/e7fffff7g198/dffffffdg44/eg180/7g67/dfffffdg108/"]

/-- Packed bitset 52 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask52 : Nat := sunMask% [
  "ffbg19/bbg14/bg31/7fffbg19/3fffffbfffffbg24/dg14/dg29/cffffffeg282/bg77/7g65/7fffff7g4",
  "0/effffdf9fffffbfffeefffff6bfff9g29/dfdfffeg23/cf9g118/7fffff7g13/dffeg11/dg29/efffffe",
  "7g41/7g97/bg14/df5g17/5fffdfdg27/dfddg26/dfdg30/9g16/5g29/5dg28/b9ffff9ffff7g29/e9ffff",
  "fdg34/ebg17/bfffffddg22/dg58/eg24/bfffff9g24/9ffe7fffff7g34/dg17/bg20/bffff7ffffeg23/7",
  "7g35/7ffff6g55/dg10/7g33/eg25/7g12/dg111/7g29/7g67/9fffffdg108/"]

/-- Packed bitset 53 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask53 : Nat := sunMask% [
  "ffbfbbff7fffff7f3fffff3bff7g11/bf3g17/7fffffffff7fffffbg19/3fff7f3fffffbfffeg11/7fffff",
  "fff9ffffffff37fbg32/4ffdffa6g17/6ffff1ff9g244/3bfffffffffe1bffff9g53/3fffff1bffff9bfff",
  "fffff7fbfff7fffff7ffdffffffffdffdff5g19/19g14/7f7fffffffff9ffdffffffff1f1fffffddffffff",
  "fff6ffff5f1fff771fffeeffff363fff9f9g17/5fffffffff4f7fff677fffffffff0ffffff6ffff0f1ffff",
  "fbg12/bg11/dffeeffffbefbffbg20/dffffffffefffffaeg10/bffdffffffffaff9fffffdfff7fffff7ff",
  "ff7f7fffffddffefffffdfdfffdfdg27/efffff77g18/7g12/dfffffbfff7fbg95/bffaf7fff3fbbffdf1f",
  "ffffffffe77fff6f5dff9f9g27/efffff373g16/7ffff1f1ffffff9ffff7bg17/9g11/dffff5g17/59g10/",
  "7dg29/9ffffdffff7g12/3fff7ffdfffffffffe9dffff9g27/dffdffeebg17/bfff1f9dg10/3fff3ebfff5",
  "f5fffff1g17/1g17/dg15/7eg12/3fffffbfff0f9fffff9g15/dffffffffbffe7fffff7g25/bffffffffcf",
  "ffff7g18/7g13/bfff77ffffeg11/75fffff7ffff75ffff75g17/7g11/7ffff6g12/7g11/dfffffdg17/5f",
  "fffffdff6f7fff6f7fff7g19/ddffffffffeg25/7g15/bffbg16/d9ffefffffceddg22/d9ffffffffcffdf",
  "faeg10/cffdfffeffff9ff9fffffbg216/"]

/-- Packed bitset 54 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask54 : Nat := sunMask% [
  "g22/bbg14/bg35/bg19/3fffffbfffffbg24/9ffffffffbffbg32/cfffffbeg17/eg263/edfffff9g53/bf",
  "ffff9g30/dffffffffdffdffdg37/7fffffffffdffdffffffffdfdfffffddg219/7g18/ddffefffffdfdff",
  "fdfdg27/effffff7g43/bg95/bffffffffbffbg22/5dg38/bf3g21/dfdg11/7g18/9g11/dffff5g29/7dg2",
  "9/9ffffdg34/e9dffff9g30/dfffebg21/bfddg20/dg25/bg34/eg12/3fffffbfff8fbfffffbg15/dfffff",
  "fffbffe7fffff7g34/cg38/bffff7g17/dg10/75ffff75g29/7ffff6g12/7g42/dg10/7g33/eg25/7g337/"]

/-- Packed bitset 55 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask55 : Nat := sunMask% [
  "ffbffbg10/3fffffbbg16/7g17/7g15/bg19/3fffff3fffffbfffeg32/bg32/cfffffeg18/effffdffdg24",
  "4/bbg10/3bg58/bfffff3bg38/dffdffdg37/7g21/df7fffffddfffffffff7g12/9fffeeffffbebfff9g29",
  "/cfffffeg11/affffff6ffffefbfffffbg12/bg11/dffefffffbffbg23/dffffffffefffffag11/bg11/af",
  "f9fffffdfff7fffff7ffffff7fffffddffefffffdfffffdfdg27/eg25/7g12/dfffffbfff7fbg95/bg16/5",
  "fffffffffefffffff7dffdfdg27/efffffff7g16/7ffffff7ffffffdfffffbg29/dffff5g17/59g10/7g30",
  "/9ffffdffff7g12/7ffffffdfffffffffefdg32/dffdfffeg22/dffdg10/bg11/5fffffbg17/5g17/dg16/",
  "eg12/3fffffffffafbfffff9g24/bffe7fffff7g25/bg33/7g13/bfffffffffeg12/dfffff7ffff77ffff7",
  "5g17/7g16/eg12/7g35/5ffffffdffef7fffff7g23/ddg34/7g15/bg19/dfffffffffdg25/dfffffffffcf",
  "ffffbg249/"]

/-- Packed bitset 56 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask56 : Nat := sunMask% [
  "ffffbbff7fffffff7fffffbbg16/7g17/7fffffffff7fffffbg23/7f3fffffbfffeg30/7fbg32/cffdffeg",
  "18/6ffffdff9g245/bg11/bffff9g53/3fffff1bffffdfffffffff7g14/dffffffffdffdg38/7g23/5f5ff",
  "fffddg140/bffbg23/dffffffffefffffag11/bffdffffffffaff9fffffffff7g12/7ffffffdg16/dg53/7",
  "g12/dg116/3fffffff1g15/eg35/efffff3f3g16/7ffffff5g12/bg34/dg17/5g11/7g30/bffffdffff7g1",
  "9/dfffffffffefdg32/dffdfffeg22/dffdg10/3fff3fbfffff5fffffbg17/1g17/dg15/7eg12/3fffffff",
  "ffafbfffff9g24/bfffffffff7g40/7g18/7g13/bffff7g28/7fffff75g34/eg12/7g11/dg23/dffffffdf",
  "fffffff6g25/dg35/7g15/bg29/defdg22/d9g14/aeg10/cffdfffeg13/bg216/"]

/-- Packed bitset 57 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask57 : Nat := sunMask% [
  "g22/3bg34/7g41/3fffffbg24/9g11/bg32/cffdffe6g17/6g263/edfffff9g53/3fffff1g30/dffffffff",
  "dffdffdg19/5g17/7g23/5fffffddg197/dg21/7g10/7ffffffffdffefffffdfdfffdfdg27/efffff7g143",
  "/effffffffbg14/efffffffdg39/3f3g23/5g11/7g35/5g17/7g11/7g30/bffffdg34/eddffffdg27/dffd",
  "fffeg22/5fddg20/7fffffff3g17/bg33/7eg12/3fffffbfffafbfffffbg24/bffe7g46/7g18/7g13/bfff",
  "f7g16/77fffff7fffffdffff75g17/7g16/6g12/7g42/dg34/dg35/7g337/"]

/-- Packed bitset 58 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask58 : Nat := sunMask% [
  "g22/3bg17/bg28/7g23/3fffffbbg26/bdf9g14/95fbg26/c6fdffb6ffffb7g11/4f9g11/bg236/3d5g15/",
  "bd9g39/2fffff2fdfffff3fffaf9ffffdffffff7g17/ddg16/ddg28/7fffff7g12/dg10/dfffffddg111/7",
  "g17/5fdfff5g11/7g49/dfff7g17/7ffff7fffff7ffffffd3dffddg10/df9dg33/7g18/bfffdffffffdg41",
  "/dg29/5fdg35/bffffffff3ffbffffffffbg53/3f3g12/dfffff9ffdfdg11/7g18/9g16/1dg28/7dg23/9f",
  "ffff9ffff9ffff7g10/bg25/9dg27/67dffbeg22/9fddg20/7fffffff7fffdg12/dbg34/effff2fffffff3",
  "fffffbfff8fbffffdbg24/9ffcdg40/cdffff6g30/dfbffff7g16/55dffdg42/47dff76g10/7f7ffff47g1",
  "1/ddg22/ddg16/7g27/eg12/7g11/47g10/dfdg324/"]

/-- Packed bitset 59 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask59 : Nat := sunMask% [
  "g22/3bg17/bg52/3fffffbg28/dfdg15/5g53/dg268/bfbg39/bfffffag43/ddg16/ddg64/ddg219/7g143",
  "/dg29/dfdg35/bg74/bfbg23/dg30/9g16/1g60/9ffff9g41/9g28/efffffeg22/bfdg29/7g17/bg34/eg2",
  "2/bfbfffffbg24/9g44/efffffeg30/dfbg22/5dg47/dg22/7g11/ddg23/dg44/eg12/7g23/dfdg324/"]

/-- Packed bitset 60 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask60 : Nat := sunMask% [
  "g22/3bg70/3fffffbg30/9g14/9g29/dfffffb6g19/9g250/dg17/9g47/dg23/7g18/dg52/7g29/ddg219/",
  "7g18/7g15/dfdg34/7g103/dg35/bffffffffbffbg62/bf3g18/9ffdfdg30/9g16/1g30/dg29/9ffff9fff",
  "f7g36/9g30/dfffeg22/dfddg28/7g17/bg34/eg18/bfffdfbfffffbg24/bg44/cg38/bffff7g16/75g52/",
  "6g18/7g11/dg23/ddg16/7g27/eg25/7g12/dg324/"]

/-- Packed bitset 61 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask61 : Nat := sunMask% [
  "g22/3bg70/3fffffbg30/9g14/9g29/cffdffb6g17/6f9g268/9g47/dfffff3fffff9g30/dg52/7g12/dg1",
  "0/dfffffddg111/7g17/7fffff7g11/7g49/dfff7g17/7ffff7fffff7ffffffffdg14/dfdg174/bg74/3f3",
  "g18/bffdfdg11/7g18/bg16/5g29/7g30/bffffdg41/9g34/eg22/9fdg21/7fffffff7g17/bg34/eg12/3f",
  "ffffbfff8fbfffffbg24/bffeg41/cfffff7g32/bffff7g16/77g52/6g12/7ffff67g11/dg24/dg44/eg24",
  "/6g13/dg324/"]

/-- Packed bitset 62 in the quad geo1r05pos y certificate. -/
noncomputable def certificateQuadGeo1R05PosYMask62 : Nat := sunMask% [
  "g22/bbg70/bfffffbbg26/bff9g14/bg54/6fbg268/9g47/dg42/dg16/dg48/dg16/ddg219/7ffff7g170/",
  "dg35/bg74/3fbg21/dfdg30/9g16/9g60/9ffff9g41/dg33/beg22/9fdg21/7g25/bg34/eg18/bfff9fbff",
  "fffbg24/bg44/cfffff7g32/bg131/dg44/eg24/6g13/dg324/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R05PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R05PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R05PosYMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R05PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R05PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R05PosYMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R05PosYMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R05PosYMask7
private noncomputable def m10 : Nat := certificateQuadGeo1R05PosYMask8
private noncomputable def m11 : Nat := certificateQuadGeo1R05PosYMask9
private noncomputable def m12 : Nat := certificateQuadGeo1R05PosYMask10
private noncomputable def m13 : Nat := certificateQuadGeo1R05PosYMask11
private noncomputable def m14 : Nat := certificateQuadGeo1R05PosYMask12
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R05PosYMask13
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R05PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R05PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R05PosYMask16
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := certificateQuadGeo1R05PosYMask17
private noncomputable def m26 : Nat := certificateQuadGeo1R05PosYMask18
private noncomputable def m27 : Nat := certificateQuadGeo1R05PosYMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo1R05PosYMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R05PosYMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R05PosYMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R05PosYMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R05PosYMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R05PosYMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R05PosYMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R05PosYMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R05PosYMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R05PosYMask29
private noncomputable def m37 : Nat := certificateQuadGeo1R05PosYMask30
private noncomputable def m38 : Nat := certificateQuadGeo1R05PosYMask31
private noncomputable def m39 : Nat := certificateQuadGeo1R05PosYMask32
private noncomputable def m40 : Nat := certificateQuadGeo1R05PosYMask33
private noncomputable def m41 : Nat := certificateQuadGeo1R05PosYMask34
private noncomputable def m42 : Nat := certificateQuadGeo1R05PosYMask35
private noncomputable def m43 : Nat := certificateQuadGeo1R05PosYMask36
private noncomputable def m44 : Nat := certificateQuadGeo1R05PosYMask37
private noncomputable def m45 : Nat := certificateQuadGeo1R05PosYMask38
private noncomputable def m46 : Nat := certificateQuadGeo1R05PosYMask39
private noncomputable def m47 : Nat := certificateQuadGeo1R05PosYMask40
private noncomputable def m48 : Nat := certificateQuadGeo1R05PosYMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo1R05PosYMask42
private noncomputable def m49 : Nat := certificateQuadGeo1R05PosYMask43
private noncomputable def m50 : Nat := certificateQuadGeo1R05PosYMask44
private noncomputable def m51 : Nat := certificateQuadGeo1R05PosYMask45
private noncomputable def m52 : Nat := certificateQuadGeo1R05PosYMask46
private noncomputable def m53 : Nat := certificateQuadGeo1R05PosYMask47
private noncomputable def m54 : Nat := certificateQuadGeo1R05PosYMask48
private noncomputable def m55 : Nat := certificateQuadGeo1R05PosYMask49
private noncomputable def m56 : Nat := certificateQuadGeo1R05PosYMask50
private noncomputable def m57 : Nat := certificateQuadGeo1R05PosYMask51
private noncomputable def m58 : Nat := certificateQuadGeo1R05PosYMask52
private noncomputable def m59 : Nat := certificateQuadGeo1R05PosYMask53
private noncomputable def m60 : Nat := certificateQuadGeo1R05PosYMask54
private noncomputable def m61 : Nat := certificateQuadGeo1R05PosYMask55
private noncomputable def m62 : Nat := certificateQuadGeo1R05PosYMask56
private noncomputable def m63 : Nat := certificateQuadGeo1R05PosYMask57
private noncomputable def m64 : Nat := certificateQuadGeo1R05PosYMask58
private noncomputable def m65 : Nat := certificateQuadGeo1R05PosYMask59
private noncomputable def m66 : Nat := certificateQuadGeo1R05PosYMask60
private noncomputable def m67 : Nat := certificateQuadGeo1R05PosYMask61
private noncomputable def m68 : Nat := certificateQuadGeo1R05PosYMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54011, 19406, 60427, 18672, 22416, 19529, 81624, 134213, 80637, 33829, 5794, 46136, 50849,
    46078, 14048, 68511, 13831, 134230, 29850, 5744, 295, 33908, 76645, 29784, 62780, 153729,
    181614, 67904, 34482, 19944, 19719, 103775, 66064, 49669, 13971, 56179, 49686, 136572, 127874,
    55881, 90891, 153766, 6165, 148963, 50428, 108897, 125405, 67227, 51075, 158020, 6721, 24350,
    1159, 111510, 18027, 30894, 6457, 149942, 134271, 87259, 101307, 1270, 134955, 39450, 91592,
    167844, 186154, 94714, 85766, 130866, 59628, 61244, 153220, 22035, 61137, 91580, 171869,
    14259, 183423, 168480, 19802, 56095, 6039, 34357, 50923, 34478, 25916, 195804, 53247, 97497,
    119044, 171075, 51184, 153212, 31904, 52884, 35012, 49651, 177311, 96879, 111667, 91251,
    130265, 174786, 135216, 7207, 158500, 71727, 90653, 32840, 60909, 78283, 33448, 77200, 34809,
    54845, 35759, 81972, 66132, 67046, 171970, 166548, 47306, 86189, 56204, 14648, 111570, 122828,
    102174, 124681, 87508, 14628, 136165, 25303, 191750, 15139, 115655, 73181, 188287, 137462,
    9010, 63875, 137613, 63918, 95464, 35975, 3074, 2570, 135692, 174864, 68948, 126024, 154569,
    122936, 173583, 42150, 166095, 148723, 105712, 126085, 207771, 73507, 73834, 122311, 26940,
    134813, 193432, 77464, 155725, 120148, 8932, 67760, 1601, 2336, 115537, 63257, 7644, 150445,
    189721, 90095, 20269, 122267, 77955, 15225, 120950, 35922, 150528, 129589, 78394, 78209,
    79425, 2585, 73318, 165416, 36085, 57339, 2677, 42131, 174844, 178480, 101585, 175575, 51823,
    176132, 95329, 150845, 188299, 190688, 92250, 41346, 115890, 15347, 98781, 40790, 171116,
    15904, 68109, 150668, 27495, 49949, 47603, 98422, 73575, 57224, 61547, 87087, 63786, 153349,
    159411, 68150, 57437, 137442, 168348, 61591, 47667, 86845, 66323, 77398, 15267, 63995, 27214,
    186675, 105998, 153851, 69236, 175601, 124779, 63687, 40808, 51476, 115712, 64309, 134322,
    51245, 87772, 155739, 8212, 220793, 93194, 106116, 145473, 96458, 155943, 206214, 208461,
    116051, 181760, 64439, 106148, 169206, 153983, 212421, 96473, 91807, 106200, 137776, 57693,
    22238, 125001, 210515, 220806, 181896, 130446, 166770, 195922, 189897, 177473, 210535, 10000,
    10059, 172113, 211874, 69939, 159112, 109458, 88187, 169285, 156109, 178650, 124325, 201010,
    126376, 210631, 166810, 173913, 189979, 151274, 106444, 165899, 182012, 168362, 182022, 48330,
    151341, 204883, 202514, 171763, 203981, 22533, 187703, 166930, 146515, 201024, 73981, 21225,
    159145, 115007, 194562, 123349, 210273, 132623, 207231, 106852, 177584, 164955, 55631, 149757,
    166478, 151559, 36874, 160020, 163627, 211662, 219317, 177628, 160069, 80598, 74153, 166215,
    10709, 132624, 127368, 93732, 136870, 191556, 156382, 158997, 128842, 88701, 208353, 10972,
    179680, 160206, 138462, 186060, 210672, 142683, 184695, 213552, 123480, 220827, 176273, 85320,
    175082, 215754, 177639, 179413, 186907, 132975, 11200, 192700, 138540, 186941, 191173, 175111,
    151838, 151840, 156478, 60291, 179712, 80069, 195685, 179974, 154798, 185388, 107249, 172665,
    170308, 12483, 38131, 140221, 164281, 184301, 65037, 218259, 197045, 183279, 126688, 206570,
    214371, 220834, 196999, 196322, 84504, 157032, 179136, 210807, 25005, 202907, 183648, 100811,
    179455, 52308, 122090, 52364, 183670, 143442, 65463, 174768, 89730, 129854, 210887, 103173,
    108488, 183713, 114661, 152884, 13268, 45745, 173454, 175416, 84861, 45786, 181287, 71350,
    198522, 183429, 76320, 180970, 32459]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [134097, 61755, 59448, 168335, 118050, 199691, 157394, 220229, 218348, 171034, 212307, 84953,
    124149, 118094, 18667, 202254]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [5500]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5500]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30712, 19390, 46008, 49179, 17154, 158143, 29753, 110149, 114673, 49282, 134167, 38753, 126832,
    13874, 23801, 30723, 33701, 17295, 86119, 134833, 52827, 141065, 33869, 196815, 22725, 168463,
    25635, 148954, 125790, 14144, 21980, 111485, 168977, 191952, 34206, 54110, 70716, 34456,
    19650, 81804, 76599, 85011, 67802, 39726, 676, 22481, 21598, 122624, 144166, 80287, 46306,
    62816, 22587, 49341, 103702, 52519, 1233, 33589, 49316, 149439, 55862, 119160, 25265, 101567,
    114032, 63131, 92570, 125811, 147993, 35234, 101535, 39100, 60676, 137046, 98027, 63345,
    217052, 35990, 192098, 48049, 39142, 19639, 18001, 61872, 47234, 162959, 59880, 97950, 90924,
    154675, 162915, 109057, 145888, 49843, 56694, 63390, 130598, 90154, 91361, 49872, 115981,
    137327, 137508, 57392, 73820, 64237, 181010, 103440, 113844, 13940, 113805, 68740, 166460,
    127789, 86636, 122284, 179529, 87802, 27411, 68922, 23065, 149576, 41814, 57350, 30228,
    148757, 126152, 69272, 87699, 126127, 195428, 127426, 51923, 128163, 127450, 114257, 111863,
    155702, 166696, 90844, 63800, 18322, 77495, 8204, 71087, 106072, 203872, 208423, 159784,
    99243, 42655, 211028, 64735, 184765, 204589, 146493, 186142, 211140, 16193, 168400, 168033,
    28304, 192018, 211256, 179663, 33621, 4452, 83501, 172537, 102861, 74535, 167249, 185375,
    215996, 217673, 66786, 68352, 119449, 179172, 168906, 143329, 65308, 138984, 149825, 65420,
    220848, 66883, 65437, 207799, 117915, 174385, 202658, 38652, 68481, 181584]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [5516, 17111, 21909, 50810, 23718, 25191, 46124, 96622, 13933, 25483, 135007, 81675, 134198,
    180222, 134148, 13871, 62856, 148440, 50845, 38845, 14039, 141521, 19428, 71932, 150183,
    68636, 122152, 87186, 5718, 134751, 136429, 95218, 46736, 127405, 137063, 19693, 51131,
    128332, 178178, 92322, 78117, 63088, 34596, 5947, 5970, 76766, 139270, 135957, 56139, 7581,
    26293, 47620, 27355, 76557, 25897, 34344, 144153, 155377, 184683, 65924, 53362, 101410,
    119584, 147964, 166747, 24596, 153836, 73420, 2772, 20950, 41983, 110505, 98462, 181720, 8162,
    40949, 181386, 123075, 9818, 69686, 125425, 16043, 213853, 88195, 196712, 21869, 142404,
    10798, 93813, 199002, 165180, 198631, 112781, 38187, 147492, 217039, 103158, 210898]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45994, 22, 50293, 17111, 25422, 49637, 25191, 23718, 46124, 134148, 97317, 19428, 68636,
    122152, 23740, 5718, 136429, 150183, 19809, 79092, 86589, 137063, 56139, 76557, 933, 34543,
    155377, 135957, 95305, 154648, 178178, 66005, 26293, 135273, 47621, 67334, 27355, 49276,
    46531, 55445, 5970, 56073, 31747, 145788, 111626, 7581, 131321, 69152, 140123, 164910, 47530,
    92737, 20950, 87741, 50526, 137566, 98462, 47639, 145068, 205541, 158068, 63825, 40949, 9818,
    145501, 69686, 204307, 213845, 196712, 53082, 132784, 93813, 199002, 220879, 99765, 198631,
    91482, 103158]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45994, 22, 5516, 17111, 76489, 49637, 61112, 23954, 79092, 173982, 23740, 136429, 72041,
    168420, 122152, 97317, 6711, 153720, 933, 86589, 158047, 33435, 26293, 95218, 17391, 55445,
    1070, 79131, 97475, 162604, 26466, 183520, 49276, 46531, 62430, 34596, 72322, 31747, 150262,
    7571, 131321, 126969, 40653, 103417, 140123, 56850, 47530, 92737, 47621, 67334, 47639, 145068,
    181720, 188160, 158068, 63825, 88195, 53082, 201526, 199002, 99765, 144612, 198631, 91482,
    112781, 187992, 214240, 216971]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [5516, 49209, 17111, 22290, 25191, 134198, 96622, 25483, 38871, 180222, 135007, 61112, 97317,
    5762, 153720, 130772, 17711, 134751, 148440, 79092, 939, 148338, 14039, 71932, 31524, 86542,
    14301, 87186, 154656, 150183, 63088, 34596, 5947, 65924, 139311, 137063, 33435, 6711, 154648,
    128332, 23759, 59583, 5718, 34344, 79131, 46736, 68679, 135957, 26293, 131321, 126969, 40653,
    27355, 78117, 55445, 35034, 50933, 184683, 139270, 51135, 188927, 105408, 165204, 103417,
    82159, 109202, 24602, 56850, 162261, 73420, 206515, 47620, 67334, 181720, 8162, 97854, 36269,
    181386, 9818, 71146, 16043, 213845, 88195, 196712, 70087, 207690, 142404, 166947, 93813,
    199002, 202573, 112781, 187204, 38187, 89602, 75991, 147492, 187992, 126824]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5516, 30712, 19390, 17111, 46008, 17154, 158143, 50359, 13874, 21905, 134167, 30723, 25191,
    22290, 29753, 33701, 134198, 46212, 25483, 97317, 17295, 141521, 180222, 96622, 59583, 134751,
    135007, 71932, 130772, 33869, 19428, 17711, 86119, 80287, 34344, 148954, 101489, 5718, 165631,
    65924, 68636, 14039, 95446, 70716, 14144, 148440, 95641, 87186, 144166, 31524, 86542, 23578,
    207635, 39726, 103702, 39605, 150183, 78117, 113844, 39100, 96558, 46306, 46736, 22587, 71815,
    51135, 81188, 63088, 1233, 49316, 49337, 108884, 137063, 119160, 6617, 676, 139270, 31307,
    145285, 128332, 1687, 76786, 148668, 92322, 135957, 101410, 85011, 110624, 101567, 92570,
    98027, 159452, 73420, 13940, 34596, 50933, 39142, 19639, 76766, 184683, 53362, 21598, 81804,
    122624, 68787, 114032, 103417, 63367, 92843, 49602, 91361, 192098, 9216, 20973, 195428, 73820,
    105775, 149610, 155702, 73589, 181720, 95218, 47155, 32806, 5970, 39037, 155027, 18001,
    113805, 165353, 171938, 165204, 131321, 217052, 41656, 15205, 86636, 63847, 36364, 166747,
    24596, 163125, 149576, 125865, 82404, 99063, 72967, 104013, 41382, 56524, 122299, 90672,
    51933, 48011, 15450, 110505, 114706, 67345, 158779, 8162, 97854, 36269, 18322, 103440, 55084,
    8204, 27355, 110867, 60781, 9818, 16043, 213853, 196712, 48280, 142404, 142455, 78543, 126570,
    86100, 16319, 10798, 79664, 93813, 33621, 211134, 199002, 142663, 202573, 112781, 185375,
    176896, 74878, 38187, 89602, 113409, 147492, 66803, 179172, 143328, 149825, 185764, 204073,
    65511, 198990, 207799, 214448, 210898, 29591, 101185]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23497, 5530, 134142, 17081, 60432, 23801, 142, 31566, 5538, 46124, 92219, 121232, 60605,
    154592, 13933, 62856, 175543, 38845, 80686, 60500, 20087, 41687, 66530, 40949, 105140]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [17081, 54181, 23801, 5538, 50810, 142, 81675, 13933, 25635, 46124, 59591, 134148, 13871, 50845,
    38845, 80686, 168977, 90557, 62856, 22481, 125790, 26293, 162915, 49843, 41687, 130598, 26721,
    20354, 76557, 34456, 60676, 1585, 25265, 125811, 92397, 119584, 166460, 56694, 63390, 27411,
    35990, 2772, 67319, 114257, 111863, 66530, 40949, 168400, 148808, 168033, 192629, 165180,
    171433, 129342, 65826, 78823]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [134142, 49209, 54181, 23801, 5538, 126832, 60432, 142, 153720, 25635, 134148, 196815, 5952,
    17562, 22481, 33435, 90557, 5762, 68679, 175543, 38871, 96850, 6925, 63131, 125811, 162915,
    145888, 63390, 136069, 141065, 49843, 56694, 109202, 27411, 35990, 9160, 162261, 20355, 57392,
    155630, 31144, 168400, 163832, 75991, 65304, 65826, 105140, 139246]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134824, 5530, 46019, 61775, 134142, 49209, 57, 105243, 60432, 31566, 59591, 38871, 5538, 92219,
    13871, 26008, 60605, 136069, 5952, 72135, 18089, 90557, 49843, 47849, 80686, 96850, 66992,
    71377, 6630, 125811, 56694, 148028, 143733, 41687, 35986, 9160, 162261, 20355, 141277, 128544,
    154439, 128786, 148808, 128831, 128848, 171433]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22, 45994, 31245, 60427, 49179, 126832, 30723, 49282, 19529, 38767, 110149, 114673, 134165,
    17938, 144081, 17437, 33829, 23740, 30782, 5643, 76489, 17281, 134215, 97317, 136429, 86701,
    17569, 85832, 22003, 122152, 25822, 168977, 19650, 120836, 71382, 92318, 22725, 149439, 90891,
    49353, 22804, 933, 61321, 34456, 85974, 113786, 56095, 61244, 67802, 31747, 196815, 6697,
    86509, 777, 134408, 72097, 135957, 1013, 31687, 6085, 167844, 61872, 59628, 67904, 113844,
    34543, 150053, 50923, 14947, 50992, 31785, 46480, 56179, 101535, 49276, 34478, 56073, 6039,
    25897, 72218, 39100, 115537, 92535, 59655, 81480, 32824, 96140, 32840, 56194, 111580, 7644,
    72389, 124681, 115646, 72649, 18143, 15139, 47376, 32505, 68841, 35234, 145964, 126127, 73828,
    98406, 174054, 137566, 63104, 87333, 162780, 154549, 125914, 8270, 186411, 1444, 79334, 96690,
    18922, 98052, 166382, 163066, 109005, 150474, 145820, 194026, 15641, 97791, 101771, 103407,
    154354, 153265, 178528, 77022, 137097, 51647, 98686, 121656, 122896, 109057, 166460, 20226,
    145888, 87802, 42126, 20315, 35975, 140403, 166577, 153851, 15314, 169058, 51454, 77104,
    80329, 131480, 9327, 188299, 66495, 73026, 51867, 90977, 87703, 64199, 64216, 131811, 98343,
    98376, 97823, 47621, 30393, 98462, 98919, 134815, 63760, 70904, 158068, 137578, 8212, 90653,
    162967, 53434, 56451, 40963, 40531, 32867, 24407, 77220, 140723, 56798, 35411, 121315, 115776,
    68922, 150736, 145052, 9168, 119864, 77398, 60619, 175601, 9304, 51845, 80340, 70999, 102313,
    118255, 63716, 51476, 179513, 40833, 150668, 105579, 127450, 73583, 122307, 55030, 2909,
    15456, 102521, 71087, 24841, 24131, 125014, 76992, 87018, 20950, 127426, 120141, 79554,
    136845, 145068, 153372, 98477, 35632, 68150, 166706, 47667, 121583, 151036, 64504, 217480,
    142158, 212429, 175776, 132058, 209744, 132075, 145190, 106200, 64555, 165492, 192471, 184765,
    172180, 198897, 178619, 186123, 132270, 156109, 207462, 178677, 42964, 211197, 191463, 53796,
    210912, 158459, 146493, 191146, 70068, 183969, 216937, 164935, 61656, 145518, 48330, 24083,
    201444, 28019, 43251, 199299, 53080, 218917, 3932, 58018, 74094, 116733, 146699, 192116,
    48446, 176880, 168400, 168047, 208367, 132784, 178855, 211287, 220886, 138483, 126649, 43842,
    132897, 190066, 4623, 16382, 172537, 128889, 198631, 91482, 117056, 169695, 74511, 43976,
    151791, 172557, 202166, 141351, 173649, 194667, 178229, 99975, 88933, 158945, 58333, 211314,
    167306, 122186, 152143, 58568, 202403, 203613, 81000, 81008, 147035, 191055, 184825, 134978,
    133381, 164125, 220620, 123800, 124891, 134687, 5319, 173873, 123832, 152310, 75506, 90446,
    18549, 29065, 205894, 194943, 201338, 58854, 58879, 100540, 75650, 65203, 160876, 211021,
    148912, 45265, 121138, 119449, 157032, 138964, 129324, 220897, 144695, 168906, 143329, 12708,
    120641, 65308, 209605, 65344, 76173, 54169, 200342, 181553, 157171, 120729, 181188, 194233,
    210207, 197837, 162564, 184365, 139868, 211591, 195569, 148600, 170953, 208220, 200667, 45634,
    174360, 113611, 170508, 68459, 13268, 65739, 13287, 174385, 140484, 201911, 108629, 219305,
    16973, 16986, 171515, 101103, 118013, 196456, 49149, 89948, 17033, 122608, 38652, 199691,
    201939, 25112, 89993, 188066, 108804, 215449, 84953, 68495, 211634, 202254, 181584]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [5500]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 4, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5500]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 4, -3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [54011, 25405, 161532, 17074, 52471, 55390, 136946, 17216, 25422, 23954, 49637, 134833, 60699,
    19453, 13874, 17234, 29746, 94627, 25538, 154930, 34093, 49466, 33869, 72041, 141151, 24232,
    61125, 76500, 131078, 167906, 67778, 158047, 5826, 6759, 6631, 60473, 101451, 18744, 53220,
    155377, 23625, 161787, 90799, 79215, 97475, 150199, 25265, 122624, 54110, 47689, 166500,
    14387, 173968, 25570, 39682, 17971, 47156, 72301, 55445, 19731, 14240, 6818, 55469, 23590,
    837, 34591, 54354, 97668, 49341, 94703, 22481, 47264, 15029, 105604, 141728, 54651, 81634,
    54033, 46648, 707, 63151, 85864, 102043, 161736, 14689, 35830, 23649, 18159, 164910, 180280,
    42192, 127412, 90960, 144509, 103545, 171185, 9391, 155834, 64309, 27299, 55797, 1233, 71553,
    68697, 46306, 134954, 196630, 188927, 111718, 14648, 153776, 51572, 147986, 141809, 126969,
    162908, 19002, 62444, 77268, 81270, 70872, 73181, 63345, 56806, 27384, 41120, 41750, 35436,
    9136, 139402, 145918, 141874, 140123, 149566, 69220, 41901, 148979, 8102, 71009, 41377,
    101622, 137329, 26901, 114251, 102447, 8877, 180142, 67334, 90700, 41558, 150698, 57236,
    184872, 73057, 112116, 2328, 145501, 146248, 106182, 128204, 27637, 42764, 181410, 187644,
    208012, 67372, 10493, 151527, 220915, 201526, 151559, 43712, 74319, 4452, 204390, 95429,
    175062, 58174, 141381, 173870, 123599, 156509, 196064, 76187, 152760, 194064, 133977, 77780,
    157225, 70559, 220208, 218322, 70565, 139175, 195502, 153551]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 4, -3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [5500]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, -5) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5500]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, -7) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [17142, 19368, 22427, 5557, 17121, 71960, 18797, 46213, 54202, 153720, 103668, 23801, 17391,
    30746, 25433, 126902, 97588, 47172, 150073, 978, 55969, 51090, 110220, 176703, 14867, 19488,
    68669, 130806, 154530, 94644, 2357, 166554, 72566, 77053, 150369, 150845, 110486, 69315,
    155082, 105776, 36580, 126394, 103553, 106982, 179282, 108479, 153011]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, -7) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [19406, 22427, 17121, 17375, 18797, 71960, 17300, 153720, 25433, 17391, 61054, 24324, 13971,
    150073, 168420, 90062, 68669, 46531, 54538, 97378, 94644, 95686, 17788, 176703, 115917, 80582,
    36580, 13630, 19488, 34357, 49651, 25586, 134293, 1270, 55969, 47172, 149158, 2357, 166554,
    7571, 118862, 162915, 7744, 72566, 77049, 150369, 36468, 153808, 95801, 20390, 150845, 110486,
    85665, 61802, 200816, 60165, 156016, 126394, 103553, 129669, 43166, 106982, 172479, 74446,
    212653, 74535, 188047, 166301, 108479, 152878]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, -5) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [54011, 18672, 19406, 30712, 46008, 25422, 13874, 23801, 79092, 49637, 76645, 17300, 46078,
    33869, 23954, 46136, 52827, 134833, 97378, 148963, 86589, 50430, 51097, 25635, 91592, 94714,
    97497, 144166, 158047, 85766, 25265, 54110, 125790, 33589, 173968, 153220, 19562, 1270, 49341,
    46648, 161787, 97475, 122624, 24350, 1070, 19944, 25916, 14259, 101307, 22481, 55445, 5886,
    134271, 97950, 35990, 171116, 14885, 39690, 49651, 47156, 14113, 62430, 21980, 71553, 837,
    134293, 46306, 60676, 49686, 26107, 114032, 7278, 115627, 125811, 102043, 153776, 118862,
    131321, 90924, 161736, 17788, 162915, 126971, 29982, 81972, 26466, 63345, 56806, 36468,
    139402, 192098, 126024, 140123, 158048, 181010, 87772, 2275, 34357, 1233, 103775, 68697,
    18027, 188927, 7571, 14648, 105604, 128453, 25303, 81270, 67046, 115655, 73181, 99008, 135692,
    73704, 129866, 95801, 176132, 164910, 42192, 127412, 124779, 8129, 40808, 103545, 137329,
    31144, 41994, 64237, 26940, 64309, 8877, 19161, 67334, 155702, 47639, 130303, 18322, 22077,
    60165, 183520, 77495, 63825, 8204, 211778, 112304, 112323, 106182, 142177, 181410, 69922,
    129669, 151274, 64870, 204843, 93498, 132485, 171763, 132508, 151527, 201526, 151559, 43712,
    74319, 74326, 4452, 144612, 176273, 74535, 175111, 179712, 215996, 179917, 139786, 182787,
    199868, 121610, 84504, 198458, 49047, 117915, 139175, 220933, 122026, 134097, 153058, 118050,
    29635, 212199, 168936, 118094, 191742]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 4, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5500]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5500]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 8, -3) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [161532, 25405, 17074, 52471, 55390, 17154, 25538, 34093, 72041, 17375, 49466, 168420, 67778,
    61137, 155377, 54538, 94627, 18744, 17391, 23625, 79201, 150199, 66011, 171185, 54354, 94703,
    60473, 95297, 63151, 47264, 15029, 95686, 129580, 55797, 17971, 25586, 46531, 72301, 34591,
    97668, 149158, 196630, 127905, 166554, 79198, 23649, 47368, 18159, 27384, 41750, 35436,
    180280, 179538, 144509, 9391, 114251, 102447, 8881, 41558, 205541, 51520, 146248, 128204,
    159797, 64735, 172214, 126394, 182022, 212653, 88886, 196064, 195502]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [17074, 25405, 19390, 17154, 17111, 29753, 61112, 72041, 81624, 34093, 295, 168420, 25601,
    33908, 25538, 61137, 53247, 66011, 26293, 5794, 153720, 14144, 49316, 18001, 25952, 71727,
    171199, 17391, 67760, 54538, 195804, 171869, 150199, 150262, 129580, 188287, 73820, 15904,
    188160, 153729, 54651, 55797, 56016, 25586, 46531, 51184, 34482, 26092, 147808, 19639, 149158,
    63151, 60909, 147993, 167716, 148667, 72801, 127789, 217052, 95464, 51740, 141925, 56502,
    51923, 114251, 68109, 8881, 80584, 96925, 205541, 137442, 103821, 64735, 126394, 206226,
    134593, 186142, 182022, 95978, 160206, 196064, 129477, 214240, 113685, 76320, 38633, 171034,
    212307, 216971]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 8, -1) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [19406, 17074, 49179, 50287, 25167, 49225, 25422, 18797, 13874, 191, 92130, 78096, 76489, 33869,
    23954, 60699, 13630, 46125, 144081, 17507, 79092, 71932, 153720, 61112, 920, 47156, 25586,
    25601, 39133, 72312, 46306, 55797, 31908, 46531, 62430, 39013, 150073, 49341, 200362, 159046,
    72041, 161554, 127891, 168420, 207635, 171935, 1233, 21980, 150053, 18027, 165631, 34093,
    19752, 65911, 39516, 71504, 87269, 25662, 30761, 14013, 76614, 25797, 130231, 143626, 17391,
    25635, 86589, 76780, 22481, 150301, 76712, 21594, 119044, 153220, 25897, 103771, 161787,
    25265, 140717, 24188, 31961, 6545, 7002, 39677, 25952, 39682, 97475, 120874, 6721, 173982,
    56016, 196630, 67683, 23625, 26092, 47324, 91616, 81208, 161816, 163066, 178163, 87018,
    114139, 15085, 98686, 179373, 20226, 33301, 2357, 61776, 92558, 111718, 8291, 161736, 14689,
    26583, 40604, 98052, 40180, 125014, 183746, 101763, 41024, 23649, 19002, 29982, 47368, 7825,
    121656, 18159, 63025, 113880, 148667, 72801, 77284, 56530, 20096, 90649, 111580, 105623,
    96351, 162915, 126969, 129580, 78302, 41023, 7744, 81270, 122896, 97013, 3131, 123004, 20024,
    129833, 164910, 175605, 135585, 115890, 179502, 118123, 32187, 47548, 171199, 24040, 150890,
    98447, 47639, 9404, 193434, 3279, 51495, 142034, 8972, 1326, 7239, 147824, 103927, 92159,
    26364, 40653, 51647, 77954, 35360, 200138, 147843, 63390, 162984, 53391, 8397, 168553, 85950,
    159611, 121315, 147971, 36468, 51740, 139402, 77364, 118887, 67273, 192098, 113910, 105890,
    69220, 173583, 15306, 2801, 20398, 8102, 70999, 96377, 85176, 41421, 109123, 69034, 134471,
    200816, 51941, 9391, 155834, 41994, 73902, 24753, 114287, 79547, 103886, 66551, 136845,
    150698, 27299, 66573, 161240, 63815, 2275, 51572, 82159, 112166, 120958, 159587, 68888, 46705,
    51706, 47050, 7993, 27384, 9136, 22788, 41834, 153836, 159541, 161213, 150807, 15314, 131480,
    73007, 54961, 71011, 144515, 119992, 114251, 98343, 60086, 105577, 122307, 153233, 15922,
    102481, 8877, 30385, 8881, 62184, 20469, 63825, 3297, 7334, 144486, 61905, 99024, 54913, 2720,
    158216, 73793, 103545, 145082, 18322, 8196, 145121, 118810, 64524, 96473, 190729, 112374,
    146248, 106182, 210494, 121002, 50650, 130438, 159863, 172066, 128567, 53741, 188995, 214911,
    175618, 151145, 123183, 52051, 102631, 27809, 10108, 181410, 220951, 71244, 116355, 198926,
    126394, 91850, 120267, 181690, 10151, 103553, 178677, 211189, 129669, 211793, 67111, 205151,
    130459, 192516, 153423, 48275, 70125, 104583, 174184, 83041, 71675, 209235, 70144, 205613,
    95978, 116599, 166913, 43294, 106779, 165300, 156225, 77537, 151423, 186787, 171314, 209666,
    114999, 106791, 139469, 43336, 148107, 180503, 181079, 187771, 151482, 201526, 169529, 36862,
    151559, 160020, 182155, 128238, 151582, 106982, 203556, 43532, 181473, 130467, 48504, 211736,
    178855, 169622, 74358, 184695, 190066, 102800, 205635, 217738, 74446, 43893, 93944, 214611,
    117070, 212653, 151791, 167213, 220040, 169763, 118408, 74535, 88886, 165926, 16415, 212027,
    58318, 88935, 158945, 80939, 167306, 128981, 207509, 163872, 112976, 207276, 182345, 21367,
    75137, 44501, 123695, 205035, 142961, 144880, 37678, 163954, 75289, 30986, 138688, 212091,
    83975, 32336, 149780, 164028, 121584, 178354, 180063, 197549, 143092, 180101, 175908, 218853,
    161424, 133365, 149328, 147179, 100360, 212103, 147217, 158491, 147255, 12203, 212509, 185679,
    18549, 107855]
private theorem eq27c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [159222, 89399, 29077, 75721, 79780, 86677, 182612, 143201, 194948, 212142, 94585, 187976,
    143235, 64995, 184301, 167549, 180821, 210138, 12540, 212151, 183279, 196278, 149098, 147506,
    120612, 196995, 68327, 139786, 167587, 191627, 199868, 124013, 198458, 119453, 157032, 179136,
    113530, 201300, 45339, 217619, 25008, 110074, 65420, 147594, 66891, 183670, 143456, 154163,
    52754, 185826, 45464, 65507, 220968, 104474, 129850, 76187, 181553, 188047, 12952, 45544,
    52784, 164529, 139096, 70559, 89866, 45600, 211591, 139875, 148602, 32400, 173789, 118959,
    120738, 191689, 13145, 113611, 200675, 100969, 45742, 197674, 29564, 220933, 113678, 175493,
    210896, 104498, 212187, 120772, 198522, 76307, 45801, 208703, 101103, 196456, 89948, 38633,
    122608, 203709, 212199, 208487, 215449, 188093, 118094]
private theorem eq27c450 : m27c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, -1) (1, 0,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [54011, 60427, 54023, 13592, 25405, 17109, 19390, 30704, 134167, 30723, 38753, 134833, 114673,
    126832, 30782, 49637, 31566, 17938, 236, 134213, 18725, 23759, 17281, 136069, 61054, 97317,
    23740, 199054, 39789, 122152, 25822, 33829, 206483, 90062, 19562, 136429, 61321, 25916, 24232,
    134230, 76641, 13831, 147808, 52827, 131119, 34206, 6085, 56151, 61234, 31747, 125790, 5762,
    144166, 80287, 1013, 31687, 46736, 50992, 33435, 51131, 66011, 1070, 68697, 60676, 158047,
    167866, 49276, 55445, 34543, 134271, 19671, 97497, 122624, 54110, 174786, 177311, 40047,
    59703, 7278, 96309, 72389, 77049, 35234, 115917, 101535, 150176, 62406, 14144, 49686, 155027,
    91592, 188927, 63151, 14648, 125811, 17820, 73181, 166460, 179538, 40808, 64199, 155082,
    90700, 64328, 9422, 188160, 158068, 68150, 183520, 49486, 72218, 67802, 56380, 96140, 32840,
    56194, 76803, 7086, 122746, 68839, 125975, 113833, 56798, 56806, 174862, 20315, 115776,
    129866, 140123, 95801, 77398, 166577, 15267, 119897, 129962, 42192, 51845, 22523, 131285,
    90977, 118255, 69049, 40833, 87703, 137329, 102361, 14885, 48003, 64309, 19159, 150672, 82493,
    77464, 96925, 136120, 111893, 71087, 211778, 142158, 159797, 191216, 217759, 42703, 184765,
    69922, 16060, 207462, 151274, 206226, 93498, 151527, 3932, 206749, 123471, 128889, 198631,
    43976, 208118, 172640, 215996, 66867, 149827, 189441, 170450, 52779, 190500, 157211, 139868,
    195569, 200307, 214240, 140484, 134077, 118034, 118050, 111205, 118073, 84953, 68481]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 4, -1) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18672, 17154, 81624, 29753, 46008, 22290, 110149, 168977, 295, 71907, 49466, 38871, 150262,
    29784, 96846, 61137, 6016, 71382, 31346, 59628, 34456, 49316, 79131, 6165, 195804, 68679,
    94714, 135957, 194041, 34357, 50430, 162171, 49353, 85766, 60473, 60909, 115627, 177222,
    171116, 80584, 62453, 14113, 67760, 19639, 22725, 167844, 79201, 115537, 81480, 92570, 154675,
    147993, 70872, 109057, 63345, 23065, 95329, 141925, 56502, 47621, 134815, 2909, 166706,
    112304, 10059, 125425, 64735, 83016, 191463, 182022, 123293, 168400, 91482, 169759, 175111,
    128950, 196064, 129477, 16990, 180970, 171034]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, -1) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45994, 161532, 17121, 136946, 25433, 55390, 110149, 5657, 76500, 68669, 52897, 94627, 19488,
    71382, 71960, 49466, 96846, 51105, 19529, 141151, 34357, 933, 34456, 61137, 97378, 50430,
    34673, 144151, 49353, 94703, 51265, 115627, 144509, 112089, 134740, 113844, 72301, 71553,
    47172, 167844, 79201, 150199, 115537, 145863, 40484, 7644, 79198, 72566, 127789, 119828,
    50593, 66402, 33603, 51454, 9304, 47621, 24750, 80582, 70904, 2909, 73057, 62453, 128204,
    42707, 172214, 202333, 191463, 216492, 168400, 91482, 112846, 196064, 117764, 210207, 195502,
    113685]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, -3) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38, 161532, 136946, 118832, 29822, 22427, 19529, 21544, 154930, 188864, 46213, 76445, 68669,
    22290, 71907, 49466, 71382, 71960, 141151, 194041, 55390, 94627, 25433, 134740, 61167, 68520,
    68679, 135957, 65987, 67698, 141649, 24324, 14375, 34673, 22725, 63312, 178185, 96846, 1189,
    47172, 6016, 79131, 72204, 39142, 49353, 47210, 56560, 154675, 67033, 72566, 50593, 66402,
    126062, 33603, 131495, 144505, 145964, 157539, 30332, 60534, 69579, 145494, 128204, 184923,
    27692, 42707, 172214, 67372, 220568]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, -3) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38, 17154, 136946, 118836, 22290, 154930, 29822, 81624, 29753, 220, 110149, 130772, 188864,
    38871, 295, 49466, 68520, 68669, 126849, 150262, 71907, 71960, 6016, 164692, 29784, 79131,
    6165, 30832, 195804, 65987, 141151, 34357, 96846, 34673, 61137, 39142, 162171, 68679, 194043,
    63312, 80300, 60909, 67033, 95329, 61167, 1189, 31726, 50430, 34596, 49366, 5977, 19639,
    95275, 167844, 14561, 178185, 56560, 145863, 122828, 18962, 154673, 147993, 168520, 66132,
    70872, 114747, 109057, 105479, 63345, 126085, 64106, 131495, 79576, 61593, 186169, 112304,
    145494, 93304, 220986, 10059, 42707, 123293, 16437, 152688, 65669, 171034, 126824]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54011, 60427, 22427, 161532, 54023, 25405, 17121, 55390, 134165, 49637, 94627, 17281, 134213,
    134833, 19529, 38753, 97317, 25433, 236, 46213, 136946, 23759, 154930, 280, 81667, 33829,
    49466, 71960, 21544, 141151, 70716, 90062, 71907, 134230, 68669, 25822, 121761, 39701, 131119,
    65987, 23740, 153194, 122152, 24255, 87202, 34206, 19453, 71382, 127874, 56151, 51131, 194041,
    101451, 39439, 135957, 103721, 134740, 76641, 81657, 50992, 77902, 31747, 24324, 61321, 19731,
    47689, 23590, 47172, 141694, 158047, 130993, 94703, 79201, 54110, 67802, 15029, 19488, 80287,
    81634, 72204, 149158, 92513, 166554, 47264, 32009, 54651, 49276, 55445, 31920, 34543, 134410,
    46480, 177311, 7278, 102043, 95686, 145964, 80340, 150845, 40783, 24750, 101535, 150176,
    14231, 68697, 5826, 837, 14947, 67698, 47210, 188927, 21704, 187413, 162780, 63151, 32840,
    33450, 7644, 1444, 162908, 178528, 72566, 7468, 47376, 68839, 166460, 35234, 52858, 144509,
    9304, 68065, 179513, 64246, 105776, 80582, 54813, 72097, 34673, 62954, 72218, 49353, 94644,
    63312, 14648, 153776, 141728, 147986, 72389, 77053, 70872, 150369, 18143, 56305, 73181,
    155475, 145888, 92673, 69124, 91349, 20717, 110359, 56798, 129867, 51371, 50593, 153808,
    166591, 85163, 57368, 36176, 51822, 33603, 51845, 119198, 40833, 87703, 64216, 97823, 112089,
    155082, 15425, 90700, 73057, 154628, 68150, 183520, 30437, 85204, 60534, 2328, 212320, 128204,
    27637, 184923, 71652, 27692, 116279, 125427, 42707, 169270, 69922, 172214, 70032, 196723,
    207667, 138053, 53792, 183969, 67372, 128019, 151527, 3932, 4025, 48459, 204390, 210686,
    175062, 91482, 221001, 174337, 102934, 112846, 207895, 196064, 180804, 213263, 147481, 133777,
    160852, 211521, 218011, 189441, 218248, 100898, 171449, 170450, 166301, 161027, 117764,
    189660, 197837, 129449, 202277]
private theorem eq33 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [45994, 22, 19390, 30723, 136069, 31566, 114673, 110149, 61054, 52897, 150199, 61244, 14240,
    39789, 199054, 167906, 90799, 126832, 17971, 145337, 54538, 22638, 24232, 31687, 97378, 19671,
    1013, 1070, 71553, 1189, 13971, 97668, 22725, 149439, 167844, 61872, 122624, 40047, 115537,
    135216, 176703, 81972, 63213, 122746, 66402, 95801, 60619, 77104, 148979, 105928, 47621,
    64309, 70904, 77464, 219686, 191463, 212337, 206749, 79632, 168400, 43842, 128889, 210207,
    195502]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [45994, 17142, 22, 19360, 52471, 30723, 126832, 76539, 87234, 21944, 14240, 55969, 150199,
    30746, 115489, 167906, 90799, 110149, 136429, 17971, 6818, 34591, 183416, 46648, 122624,
    90960, 54202, 126902, 1013, 1189, 54354, 97668, 61872, 63243, 110220, 176703, 122746, 15139,
    63228, 122877, 41750, 145918, 77104, 148979, 101622, 47621, 134322, 57244, 70904, 3400,
    212337, 95615, 168400, 43842, 218175, 76165, 184661, 210207, 77780, 179282, 13071, 70565,
    164626]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45994, 17142, 49209, 22, 19360, 19390, 29822, 136069, 77, 61054, 76539, 90639, 141649, 188864,
    150199, 30746, 90799, 18702, 17971, 145337, 22638, 19671, 87234, 110149, 114673, 14240, 55969,
    22448, 54202, 18725, 1189, 14375, 125635, 92470, 63243, 105408, 80290, 110220, 176703, 63213,
    122746, 47621, 153608, 77464, 212337, 83032, 13001, 210207, 179282]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [17142, 17109, 13592, 19390, 19360, 30723, 13552, 150011, 136069, 31566, 29822, 114673, 68520,
    17938, 90639, 61054, 188864, 101287, 18725, 76539, 130904, 199054, 97497, 61167, 141649,
    97367, 68679, 19671, 40047, 62406, 14144, 1189, 13971, 147808, 14375, 60676, 125635, 92470,
    59904, 122746, 96272, 47621, 153608, 77464, 151274, 202587]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54011, 38, 161532, 13592, 25405, 22427, 19360, 17142, 13552, 18702, 19390, 118832, 134165,
    38753, 49637, 150011, 55390, 134833, 94627, 29822, 136069, 25433, 33715, 136946, 46213,
    154930, 236, 68520, 114673, 21544, 141649, 23759, 141151, 76445, 76539, 22290, 19453, 54194,
    145337, 22310, 188864, 191952, 76641, 71382, 17938, 38828, 61167, 76566, 19671, 194041, 65987,
    134740, 149437, 111525, 18725, 147808, 47172, 147776, 25220, 15530, 105185, 15029, 50883,
    14231, 81634, 72088, 31920, 19731, 1189, 38922, 14375, 34673, 135957, 166554, 7278, 127744,
    21572, 54651, 34543, 47691, 92470, 50478, 61195, 63312, 92513, 187413, 178185, 56560, 56380,
    32009, 153790, 125924, 59904, 30047, 145964, 80340, 150847, 9328, 69049, 73057, 30437, 101535,
    62406, 933, 14144, 31726, 54069, 94644, 31988, 63243, 59703, 21704, 80300, 141728, 155557,
    143656, 155519, 76803, 85887, 67033, 72566, 103803, 7468, 122746, 155475, 122877, 125975,
    217053, 67062, 119823, 147964, 36001, 50593, 77398, 112261, 96272, 154296, 41230, 20368,
    32717, 165439, 109118, 42206, 17902, 144505, 30332, 179512, 77464, 162295, 42034, 41572,
    187540, 128204, 184923, 174477, 27692, 71259, 10378, 67372, 132507, 179564, 148626, 217638,
    122192, 189441, 204066, 38459, 218248, 190500, 220401, 129449]
private theorem eq38 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 4, -3) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [60427, 17109, 158142, 54023, 31566, 134213, 61054, 19582, 33829, 159349, 131119, 23740, 90062,
    30712, 97317, 19488, 61321, 31077, 60676, 46736, 167707, 177311, 40047, 59683, 15581, 32840,
    35234, 2677, 179538, 2219, 40833, 183520, 169270, 69922, 164454, 194237, 171481, 179282]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, -5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54023, 18708, 31566, 17121, 134213, 77, 130729, 30746, 131119, 33829, 50992, 19496, 81667,
    23590, 167707, 197018, 137087, 67698, 177311, 32840, 33603, 23740, 55445, 61321, 68697,
    105408, 110220, 63213, 41728, 129867, 103997, 51802, 163291, 198877, 3932, 210686, 13001]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, -7) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [17109, 158142, 18708, 85, 31566, 19582, 6400, 6353, 130729, 68510, 30746, 159349, 104636,
    126832, 97303, 23740, 31077, 50992, 32632, 110766, 197018, 137087, 41846, 30712, 17450, 55441,
    18819, 34469, 34607, 1310, 154530, 59683, 15581, 76903, 41728, 103997, 2677, 110673, 163291,
    28019, 138280, 13001, 194237, 171481]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, -7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [17109, 158142, 18708, 85, 134213, 31566, 19582, 220, 68510, 135065, 104636, 126832, 86115,
    31077, 167707, 15581, 30712, 101336, 17450, 55441, 1310, 60676, 154530, 46736, 32632, 131045,
    40047, 59683, 76903, 41728, 103997, 2677, 2219, 163291, 169270, 151191, 69930, 221017, 138280]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, -5) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 30712, 19390, 13592, 158142, 17109, 55390, 85, 118836, 134165, 110614, 115, 29822, 136069,
    154930, 29699, 90062, 62535, 141649, 31566, 220, 61054, 18725, 21572, 68520, 76641, 70706,
    38871, 23759, 22290, 76445, 38828, 136946, 126832, 141151, 114673, 141065, 97317, 5762, 61167,
    130844, 295, 71960, 68669, 86119, 164692, 13831, 1189, 135073, 34019, 60499, 19788, 65987,
    150262, 31077, 25916, 72218, 165801, 60676, 79131, 126849, 135063, 53203, 80287, 147808,
    47172, 147776, 5947, 6016, 39142, 46736, 188864, 72238, 140059, 14144, 96846, 14375, 34673,
    507, 30832, 52827, 139270, 135041, 85000, 150176, 31920, 31726, 54069, 95275, 55840, 24224,
    19671, 141513, 67601, 42097, 27372, 68839, 101336, 34543, 25220, 39837, 68679, 167866, 63151,
    166554, 145863, 154673, 121626, 35813, 67033, 193192, 2141, 64106, 79576, 42034, 33268,
    155027, 755, 30788, 188927, 14561, 59703, 128332, 178185, 18081, 15581, 80300, 85887, 98035,
    40567, 47810, 78335, 153921, 166747, 56798, 79425, 174862, 137487, 36001, 153808, 77394,
    56850, 96272, 109118, 42206, 2194, 179538, 144505, 40808, 2219, 64328, 98539, 22393, 35679,
    62406, 24342, 55445, 51184, 1070, 101672, 174786, 105261, 122640, 56380, 96132, 18962, 92380,
    59904, 79198, 191883, 56451, 19097, 104807, 26419, 164765, 77053, 166460, 125975, 125312,
    112176, 9034, 147964, 128128, 168856, 181368, 35975, 15267, 2677, 41259, 166081, 30047, 8626,
    186670, 131495, 157549, 91389, 69049, 77464, 36254, 162295, 61593, 56971, 186169, 24829,
    71087, 145494, 199129, 42552, 166770, 10059, 151191, 69922, 122343, 203111, 19222, 93498,
    146514, 179564, 74006, 211228, 210717, 97252, 58424, 196981, 163930, 11722, 148247, 149991,
    94393, 84124, 154473, 105066, 187183, 179019, 28948, 81085, 162124, 129221, 187992, 180870,
    217692, 45265, 12680, 25026, 76080, 183215, 38459, 190500, 65669, 152800, 220415, 194095,
    118034, 219753, 195177, 125290, 182969]
private theorem eq43 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 4, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [54011, 134824, 25405, 5538, 134833, 38753, 81624, 17154, 19562, 49637, 162171, 34206, 51131,
    87173, 130728, 134213, 67569, 97640, 49486, 6591, 34596, 35034, 194043, 137080, 1601, 103803,
    95772, 20315, 114184, 56825, 114213, 2015, 126085, 51845, 220990, 213945]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [54011, 22427, 25405, 13552, 161532, 54023, 134833, 60427, 236, 38753, 134213, 49637, 46213,
    49466, 21544, 76539, 94627, 71382, 131119, 34206, 25433, 19582, 71907, 51131, 134740, 101535,
    67677, 194043, 92513, 47210, 59683, 96309, 7644, 103803, 112261, 154296, 20368, 40833, 68150,
    30437, 69579, 128204, 151527, 194233, 171481]
private theorem eq45 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, -3) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [54011, 22427, 25405, 13552, 161532, 18708, 134833, 38753, 236, 18702, 19360, 46213, 49637,
    97303, 76539, 54194, 21544, 97640, 6591, 137025, 25433, 14231, 32806, 1310, 76566, 131045,
    19582, 134740, 68695, 34469, 153584, 80535, 194043, 92513, 59683, 103803, 129812, 103997,
    154296, 119702, 68150, 137442, 30437, 69579, 202844, 213945, 99964, 122192]
private theorem eq46 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134824, 25405, 153137, 21953, 18708, 17154, 153576, 33823, 18702, 5627, 97303, 67569, 136446,
    149270, 196, 319, 87167, 162171, 81624, 46213, 13686, 50430, 34596, 162246, 6591, 34206,
    33757, 50883, 97640, 126883, 137080, 131045, 46936, 95772, 129812, 19582, 32806, 113844,
    134341, 54813, 70825, 35034, 80535, 79182, 1601, 35122, 137172, 178519, 2485, 103803, 15205,
    86632, 148698, 8456, 56825, 153283, 104013, 51897, 10042, 163400, 211975, 202844, 213945,
    86421, 220528]
private theorem eq47 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, -1) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [17111, 30712, 17154, 21953, 31245, 18775, 13874, 17220, 81624, 22290, 97317, 29753, 115, 17300,
    191, 141065, 86119, 295, 90062, 21572, 38871, 136069, 144166, 153720, 70706, 65873, 5762,
    31524, 17437, 71932, 113844, 24342, 51184, 1015, 1070, 31687, 31077, 38910, 50923, 46736,
    90895, 30832, 1233, 14144, 39133, 134293, 25849, 50430, 25916, 46306, 155027, 141195, 207635,
    154623, 206483, 91265, 153766, 33239, 162171, 135063, 159048, 86589, 65943, 31346, 80287,
    165642, 13987, 13940, 34596, 131078, 22587, 25662, 130137, 164692, 39100, 6016, 195804,
    119160, 175543, 95218, 55445, 31637, 67227, 87173, 51131, 25952, 19639, 139270, 141513, 17651,
    79131, 986, 130806, 5947, 68679, 33435, 162227, 14133, 113805, 167844, 85000, 150262, 114054,
    56560, 189664, 154675, 7086, 191750, 23951, 114747, 113880, 166460, 153921, 52858, 87431,
    1326, 47234, 128332, 101504, 47298, 90557, 92570, 167941, 131321, 147993, 76803, 7791, 150337,
    40278, 171968, 7100, 105479, 103417, 145888, 50478, 7239, 90649, 162604, 102060, 126969,
    176670, 96809, 98035, 35122, 145411, 40587, 178329, 150498, 26391, 78335, 119056, 18105,
    40653, 125975, 113833, 15205, 140279, 66289, 81296, 61905, 192098, 56825, 73731, 41319, 2194,
    197145, 104013, 93104, 122299, 153298, 102339, 95833, 102361, 31144, 73820, 51941, 24753,
    105623, 125811, 129580, 80307, 121626, 78302, 137180, 178519, 41024, 52627, 77276, 49843,
    41043, 35349, 183797, 78209, 20291, 168856, 79425, 95464, 35975, 3084, 115776, 82538, 60065,
    56850, 96272, 8624, 41290, 81704, 69272, 153965, 120984, 2219, 69049, 51923, 120141, 47620,
    26940, 82589, 98447, 80584, 63760, 62184, 174925, 93025, 62453, 8932, 24841, 8972, 67820,
    1490, 47810, 22465, 104807, 105874, 56806, 27384, 92851, 126024, 162261, 63995, 2724, 126085,
    57392, 141176, 150809, 8068, 164795, 144515, 87699, 140447, 79524, 41994, 48003, 163096,
    73575, 19159, 155702, 82493, 181720, 77464, 64328, 98488, 55058, 20471, 24060, 95856, 22699,
    168553, 95801, 186716, 131759, 109118, 15904, 105579, 103886, 90844, 181010, 24829, 71087,
    2335, 216828, 193450, 203872, 193459, 157571, 42363, 116051, 116065, 69555, 154721, 169206,
    27564, 27613, 112304, 169228, 128525, 221027, 159797, 220986, 82893, 106236, 204908, 220317,
    156071, 217759, 202754, 10059, 123183, 118274, 211874, 219457, 69965, 180411, 207047, 198785,
    120267, 121013, 176039, 103553, 205697, 134580, 206226, 10275, 16152, 209235, 204883, 202514,
    123293, 212362, 116562, 166930, 182089, 179580, 16246, 157726, 166947, 128756, 36745, 129981,
    151513, 170637, 166478, 126502, 213934, 190808, 16319, 127599, 135907, 179663, 158997, 86731,
    116873, 128848, 168652, 132936, 205635, 104181, 146842, 202573, 209551, 169759, 112781,
    187204, 191173, 109683, 205303, 184134, 214629, 141381, 160345, 91068, 195685, 144266, 128950,
    179764, 182279, 107249, 88966, 212461, 206556, 188436, 110406, 154810, 211324, 128981, 176319,
    138633, 152012, 83792, 11685, 163930, 130108, 4887, 201639, 175183, 195588, 160652, 220503,
    220517, 107589, 160667, 80468, 161424, 187032, 187183, 170090, 103023, 81085, 157992, 24948,
    206839, 176512, 159329, 177869, 197725, 215733, 172912, 212481, 133550, 212525, 221050,
    118586, 155224, 221059, 175943, 170308, 221075, 12481, 64995, 198408, 144360, 154588, 167549,
    206861, 113409, 201112, 187992, 45230, 221102, 206867, 108131, 121498, 60847, 125247, 191643,
    12708, 65304, 84536, 25008, 149825, 185764]
private theorem eq48c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [122090, 66898, 143430, 186508, 76080, 220968, 190484, 181567, 23372, 190500, 162564, 220585,
    139868, 45626, 32400, 152846, 117819, 164556, 207799, 208660, 13185, 71797, 209032, 175416,
    210896, 153550, 29591, 180970, 49149, 162855, 175430, 171034, 215449, 38667, 161074, 90002,
    143610, 182969, 126824, 17061, 18667]
private theorem eq48c450 : m48c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1) (c48c0
  ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [38, 134824, 22416, 5538, 5516, 158143, 18672, 19390, 46008, 57, 33908, 118836, 85, 86542,
    30723, 17711, 21905, 25191, 33701, 134167, 134213, 319, 96622, 13781, 62780, 135007, 134230,
    153162, 60432, 29822, 17295, 32495, 180222, 33869, 96558, 1270, 34478, 55897, 51075, 49316,
    153253, 65924, 34206, 35012, 148954, 91580, 208715, 31566, 220, 23578, 165631, 111485, 127874,
    86701, 162246, 6165, 21598, 168480, 78117, 67904, 96850, 34344, 148338, 135073, 85633, 6617,
    19802, 81804, 137080, 68950, 31904, 47155, 15507, 30819, 158020, 101307, 66045, 15016, 78945,
    34851, 143733, 137613, 20815, 122936, 20355, 6039, 92322, 39119, 22035, 95275, 71377, 115537,
    18089, 14648, 98027, 46871, 62145, 105454, 86636, 63847, 36364, 56694, 168538, 47851, 166747,
    82263, 73318, 149576, 195259, 148756, 95575, 141925, 155630, 32806, 35034, 67760, 39037,
    39142, 18001, 148440, 51255, 191323, 90924, 85883, 40550, 86223, 131406, 122668, 153903,
    21769, 217052, 20269, 85910, 112198, 145395, 87531, 127743, 119671, 163125, 35431, 2585,
    60619, 36072, 93075, 105712, 27214, 73420, 73763, 161164, 18223, 95329, 157533, 141950,
    169123, 181812, 209138, 16043, 126376, 85682, 201024, 163554, 154439, 86100, 10798, 4251,
    93813, 172488, 207517, 91183, 11514, 177736, 115099, 195301, 180636, 122473, 201083, 62324,
    149328, 45196, 38187, 164281, 66781, 75991, 189414, 202643, 179172, 199455, 89698, 45471]
private theorem eq49 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 4, 3) (1, 0, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [134142, 5530, 141521, 46019, 101213, 14048, 140087, 371, 165801, 60500, 19529, 33681, 77909,
    13831, 14221, 94608, 92219, 76445, 18767, 86501, 9112, 22550, 55718, 80686, 137063, 71815,
    130924, 53362, 68787, 60605, 56204, 92835, 46212, 157453, 56087, 20003, 56242, 164836, 41687,
    63875, 92701, 56798, 9160, 135704, 141258, 60781, 9818, 69761, 128786, 167082, 123764, 113483]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, 7) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [134142, 33736, 92134, 33829, 46019, 371, 13831, 39726, 126832, 19529, 14176, 19842, 19406,
    54181, 31850, 130265, 56087, 56204, 104764, 97230, 60676, 49686, 136572, 137063, 53362,
    145285, 122828, 80259, 101742, 56274, 82159, 15225, 115923, 60746, 56798, 35419, 9818, 175761,
    213853, 207231, 78543, 211256, 151982, 113020, 216325, 206804, 197498, 148247, 147492, 189403,
    113483, 210807]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, 5) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [50287, 153137, 13592, 33736, 139281, 76445, 18767, 13831, 144081, 5927, 110614, 53203, 136438,
    17507, 55718, 68520, 25587, 6591, 7625, 33681, 17391, 39013, 130924, 155426, 20003, 97228,
    120052, 9112, 8022, 39045, 134279, 92318, 81825, 26172, 56242, 19097, 67046, 60746, 105894,
    112281, 9215, 41834, 2690, 2801, 55178, 211256, 206804, 197498, 148247, 113483, 147555,
    183215]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, 5) (1, 0, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134142, 50287, 153137, 5530, 60995, 46019, 17507, 139281, 14048, 18767, 71997, 76445, 134240,
    60500, 55718, 72000, 144081, 14221, 110614, 24324, 5927, 22550, 39013, 130924, 53362, 204212,
    7625, 97228, 87640, 9112, 94608, 33681, 46212, 25587, 25207, 17742, 165801, 68787, 60605,
    165204, 26172, 20003, 56242, 17864, 120052, 105894, 9215, 2690, 8022, 197498, 148247, 123764]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [22416, 5516, 19390, 46008, 18672, 25167, 50287, 13592, 19406, 30723, 114673, 130728, 33736,
    17295, 79092, 92134, 18725, 38753, 52506, 126832, 17938, 134213, 31566, 61112, 25567, 23759,
    134167, 220, 62780, 134833, 29784, 130772, 33869, 78117, 55897, 46049, 34357, 6105, 6165,
    162246, 173982, 13831, 1282, 171935, 14009, 72041, 86701, 148954, 91580, 134271, 130231,
    61234, 125790, 49651, 46531, 81867, 91592, 122624, 67802, 922, 17391, 49316, 61137, 34206,
    177311, 7278, 60909, 14648, 111580, 122828, 62145, 26466, 67046, 39013, 60676, 39037, 18027,
    19671, 94714, 111689, 78945, 130269, 162915, 56451, 47324, 105454, 128431, 115655, 73181,
    15157, 127426, 171199, 171116, 131809, 137080, 187395, 101672, 61776, 90924, 40550, 86223,
    82042, 70812, 56694, 63390, 155531, 73318, 113910, 149576, 18223, 95329, 150850, 115917,
    79547, 66551, 183777, 188160, 18322, 2275, 14990, 188927, 63151, 102086, 53434, 79334, 141223,
    92827, 109005, 26237, 124681, 15085, 63060, 41656, 82159, 122267, 86636, 112198, 22948, 87531,
    63434, 109252, 77398, 20024, 154296, 73420, 36223, 186670, 129962, 2801, 124779, 192425,
    141925, 131560, 119992, 118255, 195428, 15450, 166696, 2909, 140843, 3279, 162295, 120156,
    63825, 8204, 175761, 112374, 201280, 60238, 191216, 184765, 174987, 181690, 42925, 189979,
    129669, 70087, 130459, 88332, 112454, 24083, 166907, 201024, 181079, 211224, 93598, 201526,
    177628, 212637, 144612, 169622, 214611, 128889, 43976, 212653, 186923, 151791, 208118, 141375,
    123552, 177736, 197470, 115099, 154071, 11761, 37470, 205097, 197498, 148247, 52235, 149328,
    111350, 94445, 80103, 147255, 192062, 85603, 185679, 195708, 201691, 152370, 219279, 167479,
    113483, 182787, 45265, 121610, 124013, 168906, 147555, 200479, 185821, 189474, 183713, 214822,
    117915, 129477, 214240, 220933, 221119, 122026, 89948, 219753]
private theorem eq54 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 4, 1) (1, 0, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38, 54011, 5538, 60427, 153137, 118836, 60432, 33701, 134751, 158143, 134181, 101489, 96622,
    319, 19529, 33908, 111485, 25635, 6115, 52827, 81804, 23801, 33829, 135007, 22035, 30819,
    6591, 101307, 22481, 31904, 67904, 96558, 196815, 1270, 50933, 49341, 6617, 25265, 59628,
    98027, 104764, 153903, 135692, 6039, 33589, 34344, 35034, 49686, 136572, 18001, 148440, 85766,
    153220, 2336, 115537, 15016, 56204, 143632, 189721, 109057, 36364, 137613, 90154, 56798,
    60619, 27214, 94806, 72967, 51245, 57437, 155739, 47667, 27330, 55084, 16043, 180389, 126376,
    203111, 207231, 151840, 25005, 174768, 194165, 68481]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, 3) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [54011, 25405, 60427, 49179, 118836, 158143, 76489, 23801, 49637, 29850, 153729, 23954, 168977,
    136429, 141526, 25635, 122152, 53247, 148963, 52827, 158047, 25265, 153220, 49276, 1270,
    147808, 101307, 22481, 54110, 31747, 98027, 33829, 23740, 144081, 33908, 101535, 39690, 31908,
    25601, 39142, 49686, 59628, 56204, 177222, 190597, 55797, 56016, 34456, 62428, 196815, 33589,
    49366, 67760, 18001, 49341, 85766, 2336, 115537, 135244, 189721, 105368, 109057, 217052, 8022,
    109123, 69034, 47639, 158068, 57437, 155739, 183520, 166706, 47667, 191991, 64735, 126376,
    16060, 182022, 168400, 198631, 167213, 175111, 215996, 196456, 212199, 118073, 212307, 216971,
    68481]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 8, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38, 54011, 134824, 25405, 153137, 5538, 118836, 85, 76489, 49179, 29822, 319, 49637, 38828,
    141526, 46125, 25635, 126849, 161554, 6591, 72238, 144081, 39142, 22481, 8291, 51845, 39682,
    97640, 196815, 5977, 49686, 95275, 79182, 14561, 167866, 191323, 26172, 7625, 96351, 168520,
    128128, 114213, 8022, 64106, 69034, 175618, 126344, 155128, 183215]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, 1) (1, 0, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38, 134824, 5538, 153137, 25177, 33908, 158143, 118836, 141526, 13781, 29822, 85, 18767, 38828,
    144081, 319, 111485, 60432, 17711, 71814, 96622, 67601, 110614, 76445, 55718, 68520, 6591,
    81825, 137501, 31908, 67904, 96558, 5977, 95275, 148440, 6617, 7625, 105368, 63543, 20355,
    72967, 6039, 76657, 56016, 32806, 147808, 49366, 153253, 15507, 25220, 67760, 39142, 18001,
    30819, 165801, 53203, 2336, 14561, 115537, 191323, 26172, 143705, 98027, 189721, 56242,
    153903, 35265, 166747, 145395, 119671, 140122, 112281, 8022, 69034, 16043, 180389, 93602,
    180636, 62324, 65231, 25005, 12728, 138984, 65325, 183215, 196615]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 8, 3) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38, 134824, 25167, 13592, 50287, 5538, 158142, 55390, 153137, 19390, 19406, 29822, 67569,
    13686, 46276, 118836, 144081, 141526, 68520, 38828, 114673, 85, 23759, 134165, 25177, 220,
    157462, 78096, 319, 19788, 110614, 76445, 13831, 7002, 31566, 97640, 126849, 53203, 162246,
    14009, 755, 126832, 130737, 135073, 165801, 6591, 24232, 56016, 26092, 25220, 87269, 72238,
    31920, 35012, 23927, 49366, 95275, 72312, 81825, 64106, 81818, 34543, 39013, 60676, 30819,
    137080, 105368, 26466, 144478, 20024, 20398, 78117, 17391, 31726, 23578, 70825, 166554,
    145863, 7625, 18962, 168520, 162915, 56451, 56242, 35813, 87018, 164765, 15085, 115646, 17864,
    40300, 68941, 20355, 39682, 150176, 31908, 32806, 39119, 62428, 147808, 35034, 39142, 79182,
    94720, 101672, 105261, 14561, 167866, 191323, 56380, 78945, 134353, 85883, 26583, 191883,
    105454, 27372, 56626, 41023, 67867, 66132, 67046, 115655, 68839, 193192, 70812, 82159, 144486,
    86636, 166747, 128128, 121870, 114184, 137487, 140122, 77394, 113910, 2015, 41834, 30270,
    186670, 2801, 173610, 69034, 116162, 42552, 69888, 126344, 151191, 174987, 18388, 122343,
    178648, 114999, 74006, 211228, 93602, 130467, 190070, 58424, 58511, 148247, 201083, 179867,
    149328, 111350, 105070, 205367, 86421, 94445, 220303, 217692, 45265, 119453, 168906, 12728,
    147555, 188018, 183215, 219367, 118724, 133952, 45600, 23395, 211591, 148602, 173789, 143561,
    200667, 194095]
private theorem eq59 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 4, 1) (1, 0, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [57, 18672, 22416, 46008, 5516, 139281, 153162, 130728, 60432, 96622, 18767, 55718, 67904, 5927,
    208715, 134230, 39037, 34206, 6039, 49316, 136446, 20003, 73318, 33869, 25587, 15507, 18001,
    148440, 92318, 6165, 6617, 47324, 131406, 162510, 153903, 63060, 35265, 112198, 162067, 23065,
    36072, 18223, 55178, 16043, 88464, 154439, 74326, 172488, 11106, 180636, 107531, 62324,
    182787, 25005, 152721]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, 3) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [18672, 92134, 21926, 130728, 62535, 25635, 18767, 34093, 67601, 38753, 161554, 411, 55897,
    60499, 61167, 1189, 39037, 92318, 31949, 150301, 134213, 130844, 147776, 54069, 34673, 34206,
    47324, 73181, 47156, 14113, 96846, 68695, 18027, 161787, 124719, 61776, 113857, 194026,
    187440, 148667, 150565, 112198, 95772, 162067, 2141, 87614, 118123, 159863, 175618, 184765,
    220951, 156340, 177628, 213945, 4478, 197470, 220030, 84116, 182787, 215266]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, 1) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [57, 18708, 196, 136944, 130728, 62535, 18767, 49437, 71960, 130844, 5927, 55502, 161554, 33823,
    105200, 1189, 18027, 150301, 65987, 2141, 50883, 61167, 33268, 87167, 67003, 54069, 136446,
    135041, 96132, 47324, 194026, 8456, 47156, 96846, 134341, 147776, 14375, 131045, 61776,
    193397, 20003, 145822, 1556, 67033, 187440, 56294, 161144, 20243, 67939, 47050, 162067,
    153283, 90670, 144505, 87614, 159863, 55178, 220951, 163400, 202844, 62281, 156340, 4478,
    142996, 220528, 121139, 220361, 138985, 200479, 215266, 216842]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [57, 22416, 139281, 29713, 153178, 134240, 5643, 155354, 153162, 62535, 6369, 18767, 67904,
    208715, 55718, 5927, 39037, 49437, 134230, 49316, 411, 2141, 50883, 6039, 33268, 87167, 15507,
    92318, 55502, 136446, 150301, 65987, 73318, 153283, 162584, 33869, 96846, 25207, 147776,
    18001, 148440, 6617, 135041, 96132, 32840, 47324, 20003, 67025, 162510, 153903, 35265, 20243,
    162067, 68009, 23065, 36072, 18223, 55178, 220951, 202844, 88464, 154439, 186842, 28413, 4478,
    107531, 160939, 152721, 216842]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38, 134824, 22416, 5538, 5516, 5530, 19390, 158143, 55390, 13592, 57, 50287, 153137, 86542,
    29822, 118836, 33681, 153162, 134165, 25177, 220, 144081, 319, 5643, 134240, 153178, 139281,
    60432, 134230, 85, 18767, 76445, 32495, 17507, 5927, 65987, 96558, 35012, 49316, 91581, 96622,
    55718, 24324, 126849, 6591, 130924, 67904, 17391, 49366, 39037, 53203, 136446, 208715, 126832,
    110614, 150086, 25587, 15507, 39013, 68641, 24232, 6617, 185988, 39045, 39142, 85843, 204212,
    7625, 20003, 96631, 105368, 115646, 20355, 20398, 33869, 6039, 31908, 78117, 39119, 25207,
    60676, 95275, 148440, 135073, 81825, 137080, 166548, 78945, 126912, 14628, 97984, 56242,
    131406, 162510, 98124, 129946, 17864, 21773, 120052, 69137, 9112, 9123, 114184, 73318, 195259,
    18223, 95575, 155630, 32806, 134279, 19925, 147808, 23578, 5952, 18001, 165801, 32840, 7589,
    98015, 47324, 19097, 41023, 40242, 153903, 67046, 40300, 35265, 20243, 82159, 63847, 168538,
    109202, 145395, 82263, 119671, 35431, 22847, 140122, 23065, 77394, 105894, 36072, 2015,
    112281, 68966, 148756, 73763, 161164, 2801, 30276, 157533, 150925, 192425, 151104, 55178,
    209138, 151191, 16043, 85682, 201024, 88464, 154439, 88584, 164967, 4251, 136472, 172488,
    156420, 195301, 180636, 148247, 62324, 154472, 65231, 217692, 25005, 12728, 199455, 147555,
    76052, 89698, 212165, 45471, 18632, 23390, 149240]
private theorem eq64 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 4, 3) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [46019, 18672, 71997, 46008, 25191, 13781, 134215, 33908, 33701, 60995, 14048, 72000, 34482,
    60500, 14221, 30723, 46212, 135007, 25896, 71377, 162246, 148954, 6165, 66045, 46871, 94608,
    77911, 47155, 29861, 96850, 51255, 165204, 7644, 62145, 40550, 1819, 101742, 32910, 169051,
    86636, 87640, 27214, 141925, 10112, 143872, 132550, 149757]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, 7) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [25167, 18672, 25191, 68520, 46008, 141526, 19406, 127874, 30723, 78096, 23759, 130737, 6165,
    86701, 162246, 148954, 66045, 56694, 127743, 94608, 135007, 56016, 97640, 71377, 72238, 14561,
    15016, 62145, 40550, 153917, 217052, 20269, 86636, 112198, 68941, 20024, 141925, 132550,
    149757, 149328]
private theorem eq66 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 8, 5) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25167, 68520, 23759, 19406, 141526, 114673, 55502, 49437, 78096, 130737, 77911, 14048, 72000,
    46276, 162246, 135041, 755, 150176, 56016, 25896, 62428, 72310, 72238, 14561, 118869, 15085,
    153917, 144478, 153939, 72836, 86636, 68009, 68925, 137487, 68941, 202844, 149328, 24928,
    152721]
private theorem eq67 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [49180, 25167, 25402, 68520, 46008, 141526, 34482, 60995, 78096, 29861, 127874, 25191, 14048,
    25896, 385, 52552, 127743, 23794, 94608, 77911, 135007, 72000, 56016, 96850, 25220, 54585,
    14102, 72238, 122769, 72281, 14561, 40550, 1819, 40983, 118869, 153917, 130567, 72836, 169051,
    20269, 87805, 2514, 20024, 153293, 164774, 141925, 143872]
private theorem eq68 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 8, 7) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,4,3) (1,0,1) R05.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,4,1) (1,0,1) R05.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,4,1) (1,0,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,4,3) (1,0,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,4,-1) (1,0,1) R05.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,4,-3) (1,0,1) R05.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,4,-3) (1,0,1) R05.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,4,-1) (1,0,1) R05.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 19 dirs17 dirs19 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo1.R05.PosY
