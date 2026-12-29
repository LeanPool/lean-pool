/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R04.PosZ
/-- Packed bitset 0 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask0 : Nat := sunMask% [
  "6ff66effffff45fff4fcffce66ff6e45f464ffffffccfffcddfddfffffff7fff7fcefcccf4f444ffffff66",
  "f76f5ff5d544f4cfffffff6e766f7f444ff44fff545f4f64544fddfdffffffffcdcfcfcccccfcf654f6f6f",
  "6fcfcccf54444fffffffccdccf5ffd5fcccccfffffff777f7f75df5f555fff5f5f5f755f5f75df7fffffff",
  "dddfdfdddfdfff7f5f7f7fffdfdfdf555f5fffffff555f5fff5f5f77ff7ffffffff77ff6754ff6f74ffc75",
  "5ffe754dfc754df4fffffffddffcfdcdfdffedf47f6ffeffcdff754df4ffffff755dffff5df5f7cdffffff",
  "ff6677667f4446ffffff445f467555dg13/dddfdfcccccecfeecf6fff6ececccf545446ffffff46d44f5f5",
  "57f4c44cfffffffe67f66f45446f67ff6e45f46e45f5ce67666ffffffccdffcccfcccffffffef7f6ecedfc",
  "ed554c4ffffffcf554fdf5555e4544g13/74f446644ff46f7f46f4444f74446fffffffedcfccecdccdffff",
  "ffefefeeeefcccfcccccg12/7f555d6444cfffffff667766746f46646ff4645f4fecdfecg12/eccfccecfd",
  "ccffffff6f6f6effffff766776ffffff64554fffdddf6c454g14/cceefffeffeecdfceffdddfeccceeffff",
  "ffefcfcfffffffefecceefefeeeecccefcccceffffffecfccfffdddfeccccffffffffe7666755466667ff6",
  "667f66667e6e447464g12/ccdcfeff7c446f7f7efedccc545444ffffff44544f5f5555ccdccg15/ccceccc",
  "ffcfffffffccfeecccfecffffffeeefcccecccccfffdcffffeececcccg13/ddddfffffffeeeeefffffff6f",
  "76667f4f666ffff6ff5fefef45ecef4464ffffffefcfeccfcfecffffffef6f6ecfecec5f5475ffffff4f54",
  "6f5f55754f457fffffff7ff7ff7f45465f4ff44f5f466f444fff4564ffffffcfcfccffffffcf6f446f6f6e",
  "cfcccc7f6666ffffffff544f7fff77cfcccffffffff67ef6f64cf6f74ff4f65f46f6fc4cfe4cg12/ddfecc",
  "ecff6c44ffef6ffecfdcf64f44fffffff77c4fff5d55f66e6ffffffff67666fffffff44ffefffffff4544e",
  "f54f6ffffffffcdfcffccfeeff666ffffffffeccdef44447fffffff5555ffffffff4444fffffff6676e7f4",
  "44cf444ff5445fd77454ddc454e5ffffffcccfcdccceddcf64cf6f6feffecdcd74f4c5ffffffc454cf5fd5",
  "d54444cfffffff7777f774f546444fff667f6675d55d444464ffffffcccfcccccccdcf64446f6f6ececccc",
  "744445ffffff44545f5f555f44444g14/ddfdff55ffd555f5f755f5f555f7dffffffdddfdddffffdff7fff",
  "ff7f7fffffff555f5g13/5f5f5ddddfdfffffffeefefe7445f6444ff4445ff66666fe4444f4ffffffcefff",
  "cccdcfccf64f6ff7ffecfcdfc5444f4ffffff44f4ff7f77f7cc44ffffffff66766675555f444ff4445f666",
  "5444c44446fffffffcccfcdcfcccccf74446f6feeeffeee54f44fffffff4c54cf5f555557555g223/ef767",
  "6ff44f6ef4ff4ffffffefefeeff4464ffffffffefeeefcccceff444g14/4566ffffffff55ffff5555g12/7",
  "7f777ffffff55dff5d5df5775d55d7ff77g13/ddddffdff5757fffffdffddf55d575ffffff55d55f5fd5d5",
  "5dd55fffffff"]

/-- Packed bitset 1 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask1 : Nat := sunMask% [
  "fff7g29/7g53/7fffffff7fff7g26/7fffff6g23/efefffffffff7fffffffefffffefffffffffefffff7g1",
  "30/7g12/7fffff7fedfeffedf7g11/effefffffedf6ffeffffffdfffffff7ffffff7ffdfffffdf7g125/7g",
  "17/6fffffffff7f7g11/eg23/efff7f7fffffffff7fffff7f7g30/effff6ffffffffcdg14/efddfdg15/df",
  "cffeg17/dfffffcg12/7f7g20/dg26/dg21/7f7g14/dg81/efefffffeg23/eg12/7f7g12/6fffff6ffffff",
  "ff5f7g23/76ffffffffdg26/dffdg34/effeffcffdg11/effddfdfffffdffffffcffdg17/dg10/efffffff",
  "ffeg23/efcdfcfffdfdffffffefffffefcffcffffffffefffdffffdg12/effdffffffffdffdffffffff7g2",
  "5/cg15/effffeffffffffefff6fffffcffffdg24/dfdg14/7g14/dff6fffffcffddg16/effeffeff4ffeff",
  "ffffffcfffff7fffffffffdffffddf5ffeg12/7f7g20/dfffffcg17/cfffffeg12/dfeffe7f7g20/ddffff",
  "ffffeff7g22/dffffff5f7ffffffefffffffdffffff5ffeg14/7f7ffffffeff7ffffd5ffdfd5g26/effffe",
  "ffffffffcfffffffffefffffefefffffffffefefffeffdffffeg24/dg224/eg25/cffcffdg17/cffcfffff",
  "ceg37/dg258/5fdg21/dg29/dffffd5fdg12/7ff7f7g18/7fd7fdg27/dff7g14/7f7fffffffff7ff5ff5f5",
  "dg11/"]

/-- Packed bitset 2 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask2 : Nat := sunMask% [
  "g371/eg173/7g17/7fffffffff7g13/eg27/7g19/7g44/cdg14/efddfdg15/dfdg20/dfffffeg12/7f7g69",
  "/7f7g14/dg89/eg38/7g12/7fffff7g34/77g35/dg37/effeffcg14/efffffdg44/eg33/efcdfcfffdffff",
  "ffffefffffffcffcffffffffeg21/eg11/dffdg34/eg20/eg12/7g10/dg24/dfdg14/7g17/7fffffcffdg1",
  "7/effefffff5ffeffffffffdfffff7g17/5ffeg12/7f7g44/eg24/7f7g56/dg15/efffffffdg26/7ffffff",
  "efffffffdfffdfdg57/eg11/effffffffdg280/cffcg20/cffcfffffceg296/5g58/ddfdg38/d7g32/7g14",
  "/7g14/5ffdg14/"]

/-- Packed bitset 3 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask3 : Nat := sunMask% [
  "g126/7fffffeg23/efeg17/efffffeg15/7g160/7g11/eg11/6g17/7g17/7g125/7g17/7fffffffff7f7g1",
  "1/eg23/efff7f7g62/edg16/ddfdg15/dfcffeg17/dfffffcg12/7f7g69/7f7g14/dg81/efefffffeg36/7",
  "f7g12/7fffff7g10/7g23/7fffffffffdg26/dffdg37/eg17/efffffdg78/efcffcfffdfdffffffeffffff",
  "fcffcg45/dg50/effffeffffffffeg14/dg26/dg14/7g14/dff7fffffcg20/effeffeff7g11/cfffff7g14",
  "/dff7ffeg12/7f7g20/dg23/dfffffeg12/dfefff7f7g20/ddg11/7g29/5ffffffffeg14/7g17/7g20/dff",
  "5g74/effdg280/cffcg20/cffcfffffeg297/5fdg56/dg39/7fd7fdg45/7f7g12/5g17/"]

/-- Packed bitset 4 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask4 : Nat := sunMask% [
  "g348/7fedffffedg23/dg11/dg23/dg127/7g17/7fffffffff7g13/eg27/7g11/7g43/7ffffffffcdg14/e",
  "fddfdg15/dfdg20/dfffffeg12/7f7g69/7f7g143/7g12/7fffff6g34/76g35/dg40/effeg14/efffdfdff",
  "fffdfffffffffdg17/dg44/efcdfcfffdffffffffefffffffcffcffffffffefffdffffdg12/effdfffffff",
  "fdffdg34/eg20/eg12/6g10/dg24/dfdg38/dffdg17/effefffffcffeffffffffdg23/dffeg12/7f7g26/e",
  "g17/eg24/7f7g72/efffffffdg41/dfffdfdg51/efffffeg11/effffffffdg29/dg250/cffcg20/cffcfff",
  "ffceg296/dg53/dffffddfdg15/7g20/7g35/7g26/7ff5ffdf7dg11/"]

/-- Packed bitset 5 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask5 : Nat := sunMask% [
  "fff7g29/7g53/7g11/7g26/7fffff6g23/efeg39/7g152/dffffedg23/dg11/dg17/dfffffdg127/7g17/7",
  "fffffffff7g13/eg27/7f7fffffffff7g43/6ffffffffcdg14/efddfdg15/dfdg26/eg12/7f7g20/dg26/d",
  "g21/7f7g143/7g12/7fffff7g34/7g36/dg40/effcg14/efffdfdg15/dg17/dg44/efcdfcfffdffffffffe",
  "fffffffcffcg33/dffffffffdffdg34/cg20/eg23/dg26/dg14/7g17/efffffcffdg17/effeg17/dfffff7",
  "g14/dff5ffeg12/7f7g44/eg24/7f7g33/7g22/dffffff7ffffffffefffffffdffffff7g17/7g16/dfffdf",
  "d5g56/efeg18/dg29/dg250/cffcg20/cffcfffffeg297/5g23/dg29/dffffddfdg36/7ff7fdg45/7f7fff",
  "ffffff7ff5ffdf5g12/"]

/-- Packed bitset 6 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask6 : Nat := sunMask% [
  "fff7g18/deeffffeeff57fffffffeffffcg18/effddeg15/77ffff7f5fff5dg10/7g14/7fffff6ff7g20/e",
  "feg17/effffff7g14/7g151/dffdfffff5g11/dffdffdfffff7g17/7ffffffffdfffffdff5g17/7g14/dff",
  "6g24/dfcddeffefffffffffdfeddffff7f7ffffffffd55fffdfffdfcfdg12/7g14/df76ffdffdfff776g11",
  "/cfffdfcg17/efff7f7fffffffffd7ffff7fdg46/7g55/7g20/7f7g20/dffdg16/ddg27/7f7g14/dfffffd",
  "fdg37/eg23/efeffeg51/7f7g12/7fff777fffffffff75g12/dfddffffff77fffffffffdddg24/dffddg36",
  "/efffffeg11/effdffdfffffeg11/dg14/dg41/dfffefcffceff57cffffffefffffdfcffcg21/7g10/d57f",
  "ffffffdff57g31/7fdffffffff6ffffffeffffcffffffefeff7g10/dcg14/dg11/dfdg12/7g14/dfdeffff",
  "fcg16/ddffeffeffeff7g11/cfffff7g17/7ffeg12/7f7g20/dffeg20/cffeffeg12/ddefff7f7g10/5fff",
  "ffffffcd5g10/7g14/dg11/cff5ffffffffefffffdfffffeff7g11/dfffff7g14/dff7ffdff5g31/efffff",
  "fcffdfeffffffdfffdfcfcddfefeffeffffffcffddg15/ddffdfdfffffdfdg25/5fffdf7fffffdg15/dddg",
  "47/dfffdg139/efcffcg16/dfefcffceffffeg28/dfffffffdfffdg226/7f7g18/efeffefff5f4g12/efef",
  "feeff776g16/77fffffffff5ffffd7f5g36/7fd7fdg18/dfddg23/777ffffffffd55f5fd7f5ffff7ffffff",
  "f"]

/-- Packed bitset 7 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask7 : Nat := sunMask% [
  "fff7g25/efff77g12/cg21/ddg17/7ffffff7g15/7g20/eg23/efeg17/effffff7g175/7g23/7g17/7g17/",
  "7g17/7g44/effeffeg11/effffff7g37/7g17/7fffffffff777g11/eg23/efff7f7g10/7ffff7g48/7g55/",
  "7g20/7f7g41/dg27/7f7g14/dfffffffdg120/7g17/77fffffffff77g23/7fffffffffdg26/dffdg37/eg2",
  "3/dg17/dg60/efcffcfff57dffffffefffffffcffcg34/7g10/5g50/effffeffffffffeg14/cg26/dg14/7",
  "g14/dfdg24/dffefffffeff7g11/dfffff7g17/7ffeg12/7f7g20/dg23/dfffffeg12/ddefff7f7g10/7ff",
  "fffffffdd5g10/7g29/5ffffffffeg14/7g17/7g17/7ffdff5g50/dg13/effeffffffcffdg62/7g71/dg14",
  "5/cffcg20/cffcfffffeg297/5g24/7g17/7g15/d7g38/7fd7g47/777g12/7ff7ffffff7fffffff"]

/-- Packed bitset 8 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask8 : Nat := sunMask% [
  "fff7g25/eg12/effffcg45/7f5g15/7g20/eff7g20/efeg17/effffff7g175/7g41/7g35/7g17/6g26/cdf",
  "eg12/dg19/dfffffdfffdfcg14/7g17/6fffffdg17/cfffdfeg21/7f7g17/dg102/7g20/7f7g41/dg27/7f",
  "7g14/dfffffdg254/eg23/dg17/dg14/dg45/efcffcfff5fdffffffefffffffcffcg21/7g10/dg68/eg23/",
  "dg14/dg11/dg14/7g41/dg23/dfffff7g17/7g15/7f7g20/dffeg20/dg24/7f7g20/cdg11/7g26/dff5fff",
  "fffffeg32/7g14/dff7ffdff7g31/eg18/dg23/eg19/dg11/dg33/7g71/dg143/efcffcg20/cffcg273/7g",
  "29/5g98/7ff7g23/dg23/7g14/7ff7g14/"]

/-- Packed bitset 9 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask9 : Nat := sunMask% [
  "fff7g29/dg35/dg17/7g11/5g11/7g14/7fffff6g23/efeg17/effffff7g14/7g160/7g23/7g17/7g17/7g",
  "17/7g45/dfeffefffffffffdffdfffff7g11/dffffdfffdfdg14/7g17/7fffffffff7g13/eg23/efff7f7g",
  "15/7g104/7g20/7f7g20/dffdg17/dg27/7f7g14/dfffffdg122/7g12/7ffff77g10/7g14/ddfffffff7ff",
  "fffffffdg26/dffdg37/eg17/effdffdg78/efcffcfff5fdffffffefffffffcffcg33/5ffffffffdff5g34",
  "/dg20/cffffffffeff7g11/dg26/dg14/7g17/efffffcg17/dfffffeg17/cfffff7g17/7g15/7f7g20/dg2",
  "3/cfffffeg12/dfefff7f7g20/ddg11/7g14/dg14/5ffffffffeg14/7g17/7g20/dff5g50/dfffffefcdg1",
  "4/cffdg280/cffcg20/cffcfffffeg297/5fdg51/5ffffd7fdg36/7ff7fdg45/7f7fffffffff7ff5ff7f5g",
  "12/"]

/-- Packed bitset 10 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask10 : Nat := sunMask% [
  "fff7g29/dg35/dg17/7g23/7g14/7fffff6g23/efeg17/effffff7g175/5g11/dffdffdfffff7g17/7ffff",
  "ffffdfffffdff5g17/7g17/6g24/dfcdfeffefffffffffdffdg16/ddffffdfffffeg14/7g17/7ffdffdfff",
  "7g13/cfffdg19/efff7f7fffffffffdfffffffdg102/7g20/7f7g41/dg27/7f7g14/dg69/efeffeg96/dff",
  "dg17/dg88/dg20/dg60/efcffcfff5fdffffffefffffdfcffcg21/7g10/d5g44/7fdg20/effffffffeg14/",
  "cg14/dg26/7g41/dg23/dfffff7g17/7g15/7f7g20/dffeg20/dffeffeg14/efff7f7g20/eg12/7g14/dg1",
  "1/dff5g14/dffffffff7g11/dg29/7g38/dffdffffffffdfffffdfddg14/dffdg16/ddffdfdg33/5g28/dg",
  "192/efcffcg18/efcffceffffeg267/7g20/efeffefff5g14/efeffeeffffeg27/5g44/7ff7fdg21/dg23/",
  "7f7fffffffff7ff7ff7g14/"]

/-- Packed bitset 11 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask11 : Nat := sunMask% [
  "fff7g29/7f7g39/7g11/7g146/dg107/7f7fff7f6fffff6g59/7g20/7g12/5f5ff77f55g23/dg14/dfdfff",
  "fff7ffffffff5ff5ff5f55g19/7g17/7effffffff7ffffffffeffffeg12/eg14/6fefffffffff7fffff7g3",
  "4/7ff6ff4cffff4cg16/ddfdg15/dfdg20/7fffefedg11/7f7g14/5fffffdg20/dfffdfdg21/7f6g15/dg1",
  "27/7g12/7f7fff6g10/7g23/6efffffffdg21/df5ff7cfdg41/cffdffffffffeffcffddfdfffffdfffffff",
  "ffdfdg15/dg11/eg32/efcdfffffcfdffffffefeffefffffdffffffff6fffdffffdg12/cff4ffffffffdff",
  "dffffffff7g17/7ffff7ffcg20/cffffffdffff5efffffdffffdfffff6g18/dfdg14/7g14/7ff6ffffffff",
  "deg13/dffdffdfffff4ffeffffffffdfffff6g14/5ff7ffeeg11/7f7g26/6g24/6g17/6f7g21/effffffff",
  "eff6g22/d5fffff6f7ffffffefffffffdffdfff6ffff7g33/dfdcffffffff7ffff7g12/7f7fff7fffffff4",
  "df5ffffffefeffcfffdg14/dfdffdfffff7g12/5ffdffeffeg34/7fffff7ffdg26/7g179/dcffff75g10/e",
  "fffffddfdeff4f4ef7g12/6ffffffff4ff4ff7f77f7dfddg256/7df5g21/df5g17/7fffffffffdffff5df5",
  "g12/7ff7g20/7ff5fffff7g23/7f7g15/7f7ffffff5ff5ff5ff5fddffdffffffff"]

/-- Packed bitset 12 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask12 : Nat := sunMask% [
  "fff7g29/7g53/7g260/7g196/7g17/7g107/7ffffffffccg16/ddg17/dfdg26/eg12/7f7g47/dg21/7f7g1",
  "43/7g12/7fffffeg34/7ffffffffdg27/dg43/eg17/ddfdfffffdfffffffffdg17/dg11/eg32/efeffffff",
  "cffffffffeg10/dffffffffefffdffffdg12/effdffffffffdffdffffffff7g25/cg39/dffffdg24/dfdg6",
  "8/dg11/dg39/7f7g26/eg24/eg17/7f7g30/eg32/6g16/dffdg42/dfdcffffffff7ffff7g12/7fffff7fff",
  "ffffcfffffffffeg25/dg21/7ffdfffffeg250/ddg22/ddfffffdfdg27/dg269/dg53/dffffddfdg120/"]

/-- Packed bitset 13 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask13 : Nat := sunMask% [
  "fff7g29/7g53/7g254/7fffff7g196/7g17/7fffffffff7g13/eg27/7g11/7fffff7g37/effffffffcdg16",
  "/ddfdg15/dfdg24/efeg12/7f7g20/dg26/dg21/7f7g143/7g12/7fffff6g10/7g23/7efffffffdg27/cg4",
  "3/cffdg11/effddg17/dg17/dg44/efcdfffffdfdffffffeg10/dffffffffeg21/eff5ffffffffdffdg34/",
  "cg20/eg12/eg10/dg26/dg14/7g17/eg35/effeffffffffdfffff7g17/7ffeg12/7f7g69/7f7g30/eff7g2",
  "2/dffffff7f7g14/dffffff7g38/dfddffffffff7ffff7g12/7fffff7fffffffcff5ffffffeffffffffdg1",
  "4/dg10/7g12/5ffdffeg46/dg537/dg23/dg29/dfffffdg14/7ff7g20/7ff7fffff7g41/7f7fffffffff7f",
  "f5ff5fdg12/"]

/-- Packed bitset 14 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask14 : Nat := sunMask% [
  "fff7g83/7g256/7fff7f7fffff7g59/7g128/7g17/7eg17/eg91/4fffff4eg35/dfdg20/7fffffedg11/7f",
  "7g14/7g32/dg21/7f7g143/7g12/7f7fffeg34/7ffffffffdg27/cfdg41/eg11/efffffdffffffffdfffff",
  "ffffdfdg15/dg11/eg32/efeffffffeffffffffefeffffffffdffffffffefffdffffdg12/cffcffffffffd",
  "ffdffffffff7g17/7ffff7ffeg39/dffffdg24/dg70/dg11/dg20/5ffffffeg11/7f7g26/6g24/6g17/7f7",
  "g30/eg32/eg16/dffdfffeffff7g33/dfdcffffffff7g17/7f7fff7fffffff4fffffffffefeg23/dffdg24",
  "/effeg40/7g564/dg29/dfffffdg122/"]

/-- Packed bitset 15 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask15 : Nat := sunMask% [
  "fff7g29/7g53/7g254/7fffff7g88/7g45/dg14/dffffffff7g14/5f7dg19/7g17/7eg17/eg91/6ffffffe",
  "g58/7fffefeg12/7f7g14/5fffffdg20/dfffdfdg21/7f7g15/dg127/7g12/7fffffeg10/7g32/dg27/cg4",
  "6/dffffffffefffffddg17/dfdg15/dg11/eg32/efeffffffcfdffffffefeffffffffdg30/cff4ffffffff",
  "dffdg34/cg20/dg23/dg26/dg62/dg17/dg27/eg11/7f7g69/7f7g30/eff6g22/ddfffff6f7g14/dffdfff",
  "7g38/dfdcffffffff7g17/7f7fff7ffffffffdffffffffeffffdfffdg19/dg24/effeg43/dg537/dg23/dg",
  "29/dfffffdg122/"]

/-- Packed bitset 16 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask16 : Nat := sunMask% [
  "fff7g21/6fffffffdfffffffffcfffdfffdg15/efdg15/6f7fffff5fff7f7ffffffff6ff7ff7f6ffffffff",
  "f5fffff6f5fffdg11/dfdfffcfcffffff7ffffffffcfcfff5ff7ffffffffcfffff5fffffeg124/77g11/7f",
  "ffff7g34/7g12/7ffff7ffffff7g10/7g12/66f7f67fefffffffff545ff7g24/ccfdfeffefffffffffcecd",
  "ffdcfdg14/5f5dff6ff7fffffffff6fff6g14/dff7e45ffcfff7ffffffffccdffcccfdfcg12/cedffefff7",
  "f7ffffffdff5ffdfd5fdef77g14/76g22/7g35/eefffefeg16/7f7fff676g12/7f6fe6g10/c5ffffcdffcg",
  "13/ccffcfcfdfcg19/ef7f7fffffffeffffffddffff6g16/eeg10/efffeg18/efefffffffffefeffefffff",
  "fefeffefeg22/efeg10/ef7f7777fffffffff77fff7667fff5ff5f7g12/ccddffff7ff7fffffffeddg14/4",
  "5g10/eg19/eg26/dffffffffeffcffddg15/efdfcg13/dfdg10/eg15/7f6g15/ef45fcfff5f5ffffffefcf",
  "ffcfcffdg21/7f5ffffff5ff5ff5f5fff6ff7g26/7fffff6f57fffffffdffffffffcffcffffffff7g11/cf",
  "fcg24/eg16/7g17/efefffcg17/dfefffcfffffefffffffefffcfefff5g17/7f7g13/7f7g19/45ffeg13/c",
  "dffffceffeffeg10/eeffefdf5f7fffffff5g11/7efffffffff66f7fff66fffffffff767fff7f5dffdff5f",
  "fffffffdccfffcccfffff67fffffffffecdff7dfdg20/6f67ffffffff7ffff77g11/7f7ff77fddfd5ffdf5",
  "ffffffdfffffdfddfdff7ff7ffffffdffdfd7ffdf5ffffff5ffdffffffff7f7g27/555fffffffff5ffffdf",
  "fffffdddffdg42/5f5ffdg444/eff7f6ff6g15/efeffefff5f7ffffffffeffeefcffeeffff6g15/5f7ffff",
  "fffff5ffff55f7g13/7f7g20/75f5fdg18/ddfdg20/5df5f5ffffffd5f5ff5ff5f57ff7ffffffff"]

/-- Packed bitset 17 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask17 : Nat := sunMask% [
  "fff7g83/7g11/7g11/7g14/7fffff6g43/effffff7g14/7fffffeg232/7g12/dfdff7g24/dffdffffeffff",
  "fffffdfcdg20/dfddg19/7g17/7fffffdfff7g13/cfffdfdg17/efff7f7fffffffff5fffff5fdg108/7g14",
  "/7f7g20/dffdg17/dfffdfdg21/7f7g15/dg80/efeffeg39/7f7g12/7ffff76g10/7g12/dfdffffffff7ff",
  "ffffffdg27/eg46/dg11/effddg17/dfcg15/dg10/eg33/efcffcfff5fdffffffefffffdfdffdg33/5ffff",
  "ffff7ff7g34/dg20/cg23/dg41/7g17/eg23/dg23/cfffff7g17/7g15/7f7g50/eg18/7f7g33/7g22/dfff",
  "fff7g14/dfdffffff7g10/dg27/eff7g13/7g12/7fffff7ffffdfffff5ffffffdfffffdfddfdg12/dffdff",
  "fffff7g18/7g46/dg537/5g53/5fffff5g17/7g20/7ff7fdg45/7f7fffffffff5ff5ff5fd7ff7ffffffff"]

/-- Packed bitset 18 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask18 : Nat := sunMask% [
  "fff7g29/dg35/dg17/7g23/7g14/7fffff6g41/effffffff7g14/7g184/7g17/7g17/7g17/7g42/dffdg14",
  "/dffdg20/dfddg19/7g14/dff7ffdffefff7g13/cfffdfdg17/efff7f7fffffffffdffffdffdg102/7ffff",
  "f7g14/7f7g20/dg24/dfdg21/7f7g14/ddg68/effffeg78/dffdg14/dfddg17/dg85/cffdg20/cg60/efdf",
  "fffff5ffffffffefffffdfdg24/7g11/5g44/7fdg20/eg23/cg41/7g17/efffffeg17/dfffffdg17/cffff",
  "f7g17/7g15/7f7g20/dffeg41/efff7f7g33/7g14/7fffff7fffffdff7g14/dffffffff7g11/dff7g23/7f",
  "f7g13/7g17/7fffffffffdf5g15/dfdfffff7fffffffffdfdfffff7fffffffffdg38/5g11/dffffdg11/dg",
  "495/7f7g18/effffefff5g13/effdfffeffff6g17/7fffffffff5g23/7g20/7ff7g23/dg20/7ff7f7fffff",
  "ffff5ff7ff7ff7ff7ffffffff"]

/-- Packed bitset 19 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask19 : Nat := sunMask% [
  "fff7g21/6g17/dg43/7fffffffff7f7ffffffff6ff7ff7fefffffffff7fffff6g41/efeffffff7ffffffff",
  "efffff7fffffeg227/e6fff77feg40/dfdffffefffffffffcfeffffeg16/5ffdff6g12/6fff7g17/7eg17/",
  "edfffcfdfdfdg17/efffff7ffffffdg29/7g59/effffffeg22/77eg12/7f7feeg11/dffffcdg16/ddffdff",
  "fdfdg19/ef7f7g15/dffffeg118/ef7f777g10/7fffffeeg23/ddg17/dg27/eg19/eg35/effcffddg17/df",
  "cg15/dg10/eg15/7feg15/efc5g14/efcg39/dff5ff5fdfff7ff7g26/7fffffffdg17/dffcg23/dg24/eg1",
  "6/7g17/eg23/dfffffdg17/cfeg21/7f7g13/7f7g69/7f7g30/66f7fff7g10/7fffffffddg15/ddffffddf",
  "fffff7g38/7ff7ffffffff7ffff77g11/7fffff7ffdg23/dfdg17/dg24/7g54/dg496/eg23/eg22/efffff",
  "feg22/7fffffffffdfffffdf7g15/7g20/75f5g47/7f7ffffffdff5ff5ff5ff7ff7ffffffff"]

/-- Packed bitset 20 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask20 : Nat := sunMask% [
  "fff7g21/eg43/dg23/5fffff7g11/7ff7g11/7fffffeg32/7ffffffffefffff7ff7g14/7g234/6f7f77g41",
  "/ddfdg14/cffdg20/5ffdff6g12/6fff7g14/dff7ffdg16/dfffcfdfdfdg17/efff7f7fffffffff7g11/7g",
  "14/76g65/eg16/7fffff77g13/7f7g19/ddg24/dfdg21/7f7g14/ddg21/eg15/eg30/eg11/effffefeg22/",
  "eg12/eg46/ddddg16/ddg26/eg58/cg23/cg42/7g17/efdg15/efffffdfdg24/7g11/5g38/7g28/cg23/dg",
  "24/eg16/7g17/efeg21/dfffffdg17/cfefff7g17/7f7g13/7f7g19/eg49/7f7g31/ef7g14/7fffffffdg1",
  "5/dcg13/7g11/dff7g26/7g13/7g47/dg17/dfffff7g73/dfffdg47/dg447/7f7g18/eg22/effffffeg20/",
  "7f7fffffffff5fffffdf7g13/7f7g21/dg22/ddfdg20/7ff7f7fffffffff5ff7ff7ff7ff7ffffffff"]

/-- Packed bitset 21 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask21 : Nat := sunMask% [
  "45f4f464d6ffecdcfcffffffeeeffedcfcfcffccfdeeeefeffffffffe4f4ffffffc6ccf64dd5ffcccffcf4",
  "c4f556d4f4ffffff44cdff08f0f00092ff8cc8f812a8f0aaaafb11fff1fff0f18888f8ffffff8fe0f0ffff",
  "ff0288f00881f500cff2ffffff129ff00092ff54ccf4g108/11f1ff11d3ff9999fd3fbbf7ffffff99f1f5f",
  "f95f5999ffdffffffdff1f5ffffff1399f55993f539dff5f191f5ffd1f5f3bfffd5ddf500fff0029fff8f8",
  "ff8f8aff8888ff800fff1ff8ff199dff9ffffffffeff2ffffff8a8fff988ffbf0cffff08ff1139fff008ff",
  "f44cff4fff1f00f93ffcf89f83fb9f1af8bf81ff1f0ffcffdcfcdfcg18/0f89f06fa3f31feff0ff91f1ff9",
  "ff00f81ff4fcdf43bfbf367feffaaaafa32aaf2ffffff22faffffaaf3aaaafaffffffffeaf2ffffff22aef",
  "6eeeef733fffffffaf332bff222aaff66fef7fff3f3f393fff999f9f1b9f1f9bbf9f9f9f9ff91f1fbbbfbf",
  "ffffffff1f1g13/991f1f3dff1f3bff3fb99fff191fff5ddf5ffffff2eb2ffaaaafa3aaaf2aaaaff2af2fb",
  "ffa2f3g12/efeef6ffffff2aaaf23aa2fb2aeffafbf7f33ab2f26ee6ffffffff9df9f9f8daffeeccfc99a8",
  "f88c8af899f9f9ffffff8888f8g18/8e8af88888f9aaeffaf9b9f9ffffff8888ffccccfcfffff9f99efffc",
  "defdfffffffccefcfcfefaff8ef9f98ef8ffffffffeff8fffffffa8ef8f88ff9f8cff8f88ef9ff9efaf88e",
  "fffcfefeffffff0092ffc888f850a8f1888af800f0f4ff80f18888ffffffff8fe8f0ffffff0288f05df5ff",
  "fffffff191ff1290f0ffffff55fdf52ff2f1ffffffbfdff93ffaffefcaffaffafaffc2f1bfcaf8ffffffaf",
  "e2g10/eaf0afeafbafcff8ffc6f1bfd2f02fc2ffefcff4fff6f4g13/8fbf8f8faf8fffffffff2f1f8fff8f",
  "ffffffffaf9fffffff2faf8fcfff5f3fff2f6f6f5f2f7f2f2f6fff4fff600f4f1ffffff888df854ecf4889",
  "ef823f6ffffc4f5888cf8ffffffafe6f0ffffff0a8cf0aba6f300cff0f08ff1ffffffc6c4ff45ccf45df5f",
  "f4cd6ffecccff5eecffdcdfffccf5ffffc4ffccccffffffffcfe4ffffffff5fddff4cc4ff4ecffffeefff5",
  "ef7ff4fc6ff4cccfff0f0f0fffafff888fff1a8f2f88af8f0f0f0ff81fff88afcffffffffe0f0fffffff2f",
  "8f1f880f1f0dff0f280f1f291f0f4c4fff6eef688f8f800d2ffffffff14a8f2cc9af844fff4ffa2f3999ff",
  "9ffffff8fe0f0ffffff46ccf40f80ff24fff0ffffff52d0f80080ff6fccf400f4f00497ffd88ff810acf0c",
  "ceffc80f4f4ff96f1888cf8ffffff8fecf0ffffff038cf20884f100cff0f084f532b6f288acff45ccf420f",
  "4f0319fffa98cfa31bdf1a88ef820f4f0ff86f1f88cfaffffffefeff4ffffff339df12884ff22cff0fffff",
  "f3397ff608fffffffff0ff0f242f2ffaaaafb10aff088aaf80ff8f0ffa8f9ccecfcffffff8fe0f0ffffff2",
  "aa8f4f9a8f1f0eff0f2a2ff13b0f020a0ff44ecf422faf6afbaffffffff32faffaaabfe33f3f7ffbaffaaa",
  "afeffffffafe6f7ffffff33bbf73bb3f7fffffff2a2f7babafe22a2ff66eeff0ff4f20f92ffff98f81fa8f",
  "0cf8af80ff4f4ff80ffffacf8ffffff8fe0f0ffffff9f88f80f8ff1ffcff0ff80f1ffffff0f8fff4fecfcf",
  "0f1f446f7ff88f9fc59f9f5acfbfcfffffffff5f5g25/2f9f419f5f580fff4f4f5ff32f3f662f3ffccfdfc"]

/-- Packed bitset 22 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask22 : Nat := sunMask% [
  "45f4f464d6ffecdcfcffffffeeeffedcfcfcffccfdeeeefeffffffffe4f4ffffff46ccf64dd5ffcccffcf4",
  "c4f556d4f4ffffff44cdff00f0f00092ff8888f812a8f0aaaafb11fff1fff0f18888f8ffffff8fe0f0ffff",
  "ff0288f00881f500cff2ffffff129ff00092ff54ccf4g108/11f1ff1193ff9999fd3fbbf7ffffff11f1f5f",
  "f91f5999ffdffffff9ff1f5ffffff1399f51993f531dff5f191f5ff91f5f3bfff55ddf500fff0029fff8f8",
  "ff8f8aff8888ff800fff1ff8ff1999ff9ffffffffeff2ffffff8a8fff988ffbf0cffff08ff1139fff008ff",
  "f44cff4fff1f00f93ff8f89f83fb9f1af8bf81ff1f0ffcffdcfcdfcg18/0f89f02fa3f31feff0ff91f1ff9",
  "ff00f81ff4fcdf433fbf367feffaaaafa32aaf2ffffff22faffffaaf3aaaafaffffffffeaf2ffffff22aef",
  "66eeef733fffffffaf332bff222aaff66fef7fff3f3f393fff999f9f1b9f1f9bbf9f9f9f9ff91f1fbbbfbf",
  "ffffffff1f1g13/991f1f3dff1f3bff3fb99fff191fff5ddf5ffffff2ab2ffaaaafa3aaaf2aaaaff2af2f3",
  "ffa2f3g12/efe6f6ffffff2aaaf23aa2f32aeff2fbb7f33ab2f26ee6ffffffff99f9f9f89affeeccfc99a8",
  "f8888af899f9f9ffffff8888f8g18/8a8af88888f9aaeffaf9b9f9ffffff8888ffccccfcfffff9f99efffc",
  "defdfffffffccefcf8fefaff8ef9f98ef8ffffffffeff8fffffffa8ef8f88ff9f8cff8f88ef9ff9efaf88e",
  "fffcfefeffffff0092ff8888f810a8f1888af800f0f4ff80f18888ffffffff8fe0f0ffffff0288f05df5ff",
  "fffffff191ff1290f0ffffff55fdf52ff2f1ffffffbfdff93ffaffafcaffaffafaffc2f1bfcaf8ffffffaf",
  "e2g10/eaf0afeafbafcff8ffc6f13fd2f02fc2ff6fcff4fff2f4g13/8fbf8f8faf8fffffffff2f1f8fff8f",
  "ffffffffaf9fffffff2faf0fcfff5f3fff2f6f6f5f2f7f2f2f6fff4fff600f4f1ffffff888df854ecf4889",
  "ef823f6ffffc4f5888cf8ffffffafe6f0ffffff028cf02ba6f300cff0f08ff1ffffff46c4ff45ccf45df5f",
  "f4cd6ffecccff5eecffdcdfff4cf5ffffc4ffccccffffffffcfe4ffffffff5fddff4cc4ff4ecffffeefff5",
  "ef7ff4fc6ff4cccfff0f0f0fffafff888fff1a8f2f88af8f0f0f0ff81fff88afcffffffffe0f0fffffff2f",
  "8f1f880f1f0dff0f280f1f291f0f4c4fff6eef688f8f80092ffffffff10a8f2889af844fff4ffa2f3999ff",
  "9ffffff8fe0f0ffffff46ccf40f80ff20fff0ffffff1290f00080ff6fccf400f4f00097ff988ff810acf0c",
  "ceffc00f4f4ff96f1888cf8ffffff8fe4f0ffffff038cf20884f100cff0f084f532b6f288acff45ccf420f",
  "4f0319fffa98cfa31bdf1a88ef820f4f0ff86f1f88cfaffffffefeff4ffffff339df12884ff22cff0fffff",
  "f3397ff208fffffffff0ff0f202b2ffaaaafb10aff088aaf80ff0f0ffa8f9ccecfcffffff8fe0f0ffffff2",
  "2a8f4f9a0f1f0eff0f2a2ff13b0f020a0ff44ecf422f2f6afbaffffffff32faffaaabfe33f3f7ffbaffaaa",
  "afeffffffafe6f7ffffff33bbf73bb3f7fffffff2a2f7babafe22a2ff66eeff0ff0f20f92ffff98f81fa8f",
  "08f8af80ff0f4ff80ffffacf8ffffff8fe0f0ffffff9f88f80f8ff1ffcff0ff80f1ffffff0f8fff4fecf4f",
  "0f1f446f7ff88f9fc11f9f5a8fbfcfffffffff5f5g25/2f9f419f5f500fff4f4f5ff32f3f622f3ffccfdfc"]

/-- Packed bitset 23 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask23 : Nat := sunMask% [
  "f7f7g20/eeeffefdfdffffffffeefffeg19/7g17/cefff77f7f5g15/7f6g13/7fff7ffeffff7fff7g11/ef",
  "fffffffeg11/effeffe7g141/5f5g19/7g11/5fffffffdg15/7fffffff7fffffff7f7fffffff5dg10/7g11",
  "/efff6g14/effefffffff6fff7g20/effeffffffdefffffeeg10/6dffff7dfffddcg30/df7ffcffefffff4",
  "g11/eg26/e7f7g14/dffdffc5g38/77g27/7fffffff7g22/7fffff77g13/7f7g13/dfdg53/7f7g14/dffff",
  "ddg33/eeeg27/efeffeg185/efcfffeg11/eg11/efffffffefffdg13/dffffffdg35/edf7ffffff6ff5f4f",
  "fffffeg32/7g10/dg24/7g22/dffffffffeg11/effffffefeg11/effcefeg11/cffffff7f7ffdg14/5g13/",
  "eg47/6fffdfefff7g13/7fff7g13/cf5f5g19/ddffeg13/cg12/eg10/efffefff7f7g20/cdg26/5ffdfffd",
  "ffffccf5ffffffffeg11/eg11/7fffff6ef7fffffffffeffff5ff7ff5ff7g11/dg15/dedfefcfffffcfdfe",
  "fffffffdg12/effefffffffefffffeeg10/ecg10/ddg10/dg16/55fffffdffff75g58/5fffffddg119/eff",
  "feg18/edcffeeefdfffffffffdfffeffffffefeffeg13/eg23/dg119/efffeg19/eeffeg24/effff7fffff",
  "f77g18/efffffffff77e7g11/7f7g27/5g13/eg20/effceffff7g31/dfdg21/dg41/7ffff7ffff7fffffff",
  "7ffff77f7f77ff7ffffffff"]

/-- Packed bitset 24 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask24 : Nat := sunMask% [
  "fff7g20/effffeg17/eg45/7f7g15/7g71/7g175/7g41/7g53/eg119/eg11/eg150/7g20/7f7g69/7f7g54",
  "/eg220/efffffeg105/7feg39/7g79/eg137/7g17/7g15/7f7g23/eg45/7f7g63/7g41/7g17/7fffff7g31",
  "/eg324/effffeg17/eg279/7f7g27/7g43/7g120/7ff7fffff7ffffffff"]

/-- Packed bitset 25 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask25 : Nat := sunMask% [
  "fff7g43/eg42/7ff7g17/7g71/7g175/7g41/7g173/eg11/eg150/7g20/7f7g69/7f7g54/eg226/eg105/7",
  "g41/7g79/eg45/7f7g89/7g17/7g15/7f7g23/eg45/7f7g486/effffeg17/eg197/eg111/7g13/eg150/7f",
  "f7fffff7ffffffff"]

/-- Packed bitset 26 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask26 : Nat := sunMask% [
  "fff7g20/eg17/eg47/7ff7g17/7g71/7g175/7g23/7g17/7g35/7g17/eg107/7g23/eg27/7f7g21/7g98/7",
  "fffff7g14/7f7g69/7f7g54/eg29/effffeg203/eg11/eg81/7ffffffffeg32/7g79/eg65/7g71/7g17/7g",
  "15/7f7g23/eg45/7f7g48/7g14/7g20/eg35/7ff7ff7ff7g134/7g221/effffeg24/effffeg185/eg29/7f",
  "fffff7g44/7f7g27/7g43/7g107/7g12/7ff7ff7ff7ffffffff"]

/-- Packed bitset 27 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask27 : Nat := sunMask% [
  "g90/7ff7g17/7f6g41/eg23/efff7g163/7g35/7g17/7g167/eg17/eg119/7g30/7g20/7f7g69/7f7g84/e",
  "ffffeg203/eg11/eg123/7g79/eg23/eeg20/7f7g89/7g17/7g15/7f7g23/eg41/efff7f7g48/7g35/eg11",
  "/7fffff7ff7g14/7ff7ff7ff7g206/7g130/eg23/eg17/effffffeffffeg161/eg23/eg29/7ffffff7g29/",
  "7ff7g11/7g43/eg23/eg108/7ffff7g12/7ff7f77ff7ffffffff"]

/-- Packed bitset 28 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask28 : Nat := sunMask% [
  "fff7g31/eg11/eg24/7g16/77ff7g17/7f6g17/7g11/7g11/eg23/efff7g31/6g111/7g19/7g11/7g23/7g",
  "15/7f7g60/7g35/eg23/7fffff7g40/eg17/eg83/7ffffff7g28/7g29/77g20/7f7g17/7g51/7f7g29/7g5",
  "4/effffeg191/eg11/eg11/eg47/eg33/7g41/7g37/7g41/effffffeg17/eg20/7ff7g88/7g29/7fff7f7g",
  "17/6fffffeg17/eg27/7f7g29/6g111/7f7g17/6g11/6g23/eg47/6g66/7fffffeg17/7g130/eg23/effff",
  "feg11/effffffeffffeg161/eg23/eg29/7ffffff7g22/7ffffff7ff7g11/7g19/efffffffff7g13/eg23/",
  "eg39/7f6g12/7ffff7fffffeg41/e7ffff7g12/7ffff77ff7fffffffe"]

/-- Packed bitset 29 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask29 : Nat := sunMask% [
  "g47/eg41/77ff7g17/7f6g17/7g11/7g11/eg23/efff7g143/7g31/7g39/7f7g185/eg83/7ffffff7g59/7",
  "g20/7f7g69/7f7g281/eg11/eg93/7g41/7g79/eg45/7ff7g88/7g33/7f7g69/7f7g312/7g23/7g130/eg2",
  "9/eg11/eg173/eg83/7g51/7g13/eg23/eg126/7fffff7ff7ffffffff"]

/-- Packed bitset 30 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask30 : Nat := sunMask% [
  "g72/7g40/6g29/7g11/eg23/efff7g143/7g31/7g39/7f7g185/eg90/7g80/7f7g69/7f7g387/7g41/7g79",
  "/eg24/eg20/7ff7g122/7f7g17/eg23/eg27/7f7g141/7f7g29/6g323/eg185/eg125/eg23/eg23/eg54/7",
  "g53/7g23/7ff7ffffffff"]

/-- Packed bitset 31 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask31 : Nat := sunMask% [
  "g111/7f6g41/eg23/efff7g143/7g19/7g51/7f7g185/eg149/7g21/7f7g69/7f7g84/eg344/7g79/eg24/",
  "eg20/7ff7g122/7f7g23/eg17/eg27/7f7g141/7f7g168/7g178/eg191/eg23/eg59/7fffffffff7g11/7g",
  "43/eg23/eg39/7g68/7g23/7ff7ffffffff"]

/-- Packed bitset 32 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask32 : Nat := sunMask% [
  "g113/6g29/7g11/eg23/efff7g31/6g111/7g71/7f7g185/eg90/7g80/7f7g69/7f7g29/7g357/7g41/7g3",
  "7/7g41/eg24/eg20/7ff7g118/7fff7f7g17/efffffeg17/eg27/7f7g29/6g113/7g29/6g71/eg245/efff",
  "ffeg185/eg23/eg81/7g19/efffffffff7g13/eg23/eg41/eg12/7g52/e7g23/7g11/"]

/-- Packed bitset 33 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask33 : Nat := sunMask% [
  "fff7f57g18/eg16/eg23/eeg11/dfffdffffff7ff7ffffffff7cfffffdf7g14/57g22/cddg12/7ffffffff",
  "4fffffcdd7ff55g10/57dfffffffff55dg112/7ffff77g10/7ffff7g14/dg27/57ffff5ffff57fdff5f7df",
  "f5ffdff5f7ffffd7dff5fefff66g31/dg27/eeffffdcdffff5dfffffffff57dfff7fffff54dff6g23/7ffd",
  "ffeg14/dffcg23/efff7f7fffff7ffdff5ffdffcfff7ffffdfffffffff67g34/eefffeg18/77ffffeeffff",
  "77fffffffff776ffff77ffff76fff7fff7f7f7g11/5fffffdg12/dg34/dd7f5ffdffdf7fff7ffdg10/5fff",
  "7ffffffeeg10/7efff6feg28/eg11/6efffe7ef7ff7g10/77ff7f77ff7fffffffffdg16/ddfffffddg15/c",
  "ddg22/edfffdddg27/dcdffffffffdg37/dfffcg19/efffcfeg21/efffffffefffeffffff76g11/4fffffc",
  "dg11/dfffecdg21/66ffff5ff7fffffffff7d7g25/dg12/7g25/dffeg23/cefffffffdfffffdffdfff7f4f",
  "fffffffdff4fffff5g13/efffffefffeg17/dg19/6fffcfefff5f7g11/6fff6f7fffffffff6f4f7f5g19/c",
  "dffeffffffffdfffccdfffffffffeg11/4edffefff7f7dfdff5f7dff7fffffff7ffff55dff4fff7ff6g11/",
  "7efffffddg15/dcdfffffffffeff7g10/dfff5ddfff5fdfffffffff7ef7ff7ff7ff7fdffff5fff5g13/5ff",
  "f7fdg17/dfffdg19/7fffdfdfff5f5fff5f7fff5fffffff7fffff7fff7fdffff67g10/ddg22/dddfffffff",
  "ffeg11/47dfffffffff75g10/57dfff77g119/6f7f6f7g11/5fff7fffffeffffffffdffffcdg28/cf7fff7",
  "dff5g13/7g119/6fff6eg11/76fffffefffeg27/7ffffffff77ffff7ff7f7fffffff6f7f7feffff77f7ff7",
  "efffffff7ffeg22/eg17/effffffeg13/dffeefdff7ffdff7ffd7f7g17/ef4f7f4g12/dffff7fcfffeg37/",
  "effff5ffff5f5fff5f6f7ff76f7ff77f7fffdffff"]

/-- Packed bitset 34 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask34 : Nat := sunMask% [
  "fff7g21/eg16/eg23/eeg22/7ff7g17/7g15/7g55/7g15/7g201/7g31/efff6g61/efffffeg17/7dg38/7f",
  "fdffeg17/cg23/efff7f7g14/dffffff7g98/7fffff77g13/7f7g13/dg55/7f7g14/dg69/eg208/cg19/ef",
  "ffcg78/eg32/7g11/7g67/eg23/cg41/7g19/efffeg17/dg19/efffcfefff7g13/7fff7f7g13/7f7g19/dd",
  "ffeg13/cg23/efffefff7f7g48/7ffffffdg16/dcg28/7g17/7ff7ff7ff7fffffffff7fff7g13/5fff7fdg",
  "17/dg27/dg25/7g28/ddg22/ddg46/57g451/7g25/eg17/eg29/7fffffffff7g21/7f7g21/dg46/7ffff7f",
  "ffffff7f7ff77f7ff7ff7ffffffff"]

/-- Packed bitset 35 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask35 : Nat := sunMask% [
  "g66/eg23/7g20/7g71/7g163/7g14/dg38/5ffdffdfffff5g90/dg17/dg40/7ffdffeg17/eg41/5fffffff",
  "ff7g14/7g59/7g11/7g11/7g20/7f7g32/dg35/d7f7ffdg81/eg208/eg23/dg42/7g68/7g11/7g91/dg17/",
  "dfff7f7g17/5g23/eg41/cfffff5g17/7g15/7f5g23/effffffffdfffdg11/eg11/4ffffffff7f7dffff5g",
  "30/6g11/7g35/eg17/5fffff5g11/7ff7ff7ff7g31/7g53/5fffffdfffffdg36/dg47/5g23/5g148/7ffff",
  "feg45/7fffffff7g137/eg23/eg59/7fffffffff7g11/7ffeg40/eg23/effffffffdffffff7g23/7fdg66/",
  "5ffffdfffffdfff7ff7ff7ff7ff7ffffffff"]

/-- Packed bitset 36 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask36 : Nat := sunMask% [
  "g25/eg40/eg44/7g15/7g37/7ffffffffeffffffdf7g217/7g17/7g13/efff6g60/efffffdg17/dg40/7ff",
  "dffeg17/cg23/efff7f7ffffffffdg12/7g15/7g89/7g13/7f7g13/dfffffdg49/7f7g206/dg86/cg23/cg",
  "62/dg45/dg13/d7g67/eg23/cg14/dg26/7g19/efffeg17/dg23/cfefff5g17/7f7g13/7f7g19/efffeg13",
  "/eg22/effffffff7f7g33/7g15/effffffdg15/dcg10/eff7g15/dg19/7fffff7g27/7fff7fdg45/dfffff",
  "5g19/7g29/dg23/dg24/dg474/7g25/eg17/effffffeg32/7g21/7g23/dg46/dffff5g30/"]

/-- Packed bitset 37 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask37 : Nat := sunMask% [
  "fffff5g19/eg53/dfffdg27/7g69/df7fffdg23/5dg112/7fffff7g30/dg27/dg10/5fffffdfffff5fffff",
  "ff7fffffffff7feffffeg59/eg12/dg22/ddg27/7ffdffeg17/eg27/7f7g11/5fffffefff7g15/7g81/7g2",
  "1/7f7g32/dg36/7f5ffdffffffff7g17/7g221/dg65/dg62/dg17/dg42/7g91/dg17/dfffff5ffffffffdf",
  "fdfffff5g23/eg41/cfefff5g13/efff6g11/7fff7f5g19/efffeffffffffdfffdedg21/cffffffff7f7df",
  "dffdg23/6g25/dg16/dcg10/eg18/dffffdg12/ef7fffff7g33/dg45/dfffff5fdfffdfffff5fffffff7ff",
  "fff7fff7ffffffe7g11/dg23/ddfffffffffeg11/efdg10/dg17/7g121/7f7g17/7fffffeg45/7ffffdffd",
  "g133/efffeg13/6fffffefffeg57/7f7fefffff7f7fffefffffff7ffeg22/eg17/effffffeg16/efffffff",
  "fdffffff7g21/5fff4g12/dffff7fdfffeg47/5fdg17/7g10/"]

/-- Packed bitset 38 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask38 : Nat := sunMask% [
  "fffff76fffffefdffdfffffffeg12/dfffeg30/ddfffecdffdg18/7fdffffff7fcf7ffffffdffffffffdg1",
  "5/7fffffffeg23/cfff7fff5dff7g20/dff4g109/7g12/dffdfffff7g14/dg32/dfffff7fffff5fffff7ff",
  "fffff7fffffffff7feffff6fffffeg12/cg17/dg22/eg12/4g11/7ffff67fffffdg16/efdffc7fffffffdf",
  "feg12/effffeg18/7ffff56ff7f7g17/66ff7ff7ffff4ffffff77g58/7ffff7fffff777fffffffff7f7g19",
  "/7f7ffffffffdffdfffff5g14/d7g34/d7f5ffdff5g15/7ffffdff7fffffffef7ffffffff7efff6feg13/7",
  "g14/eg11/6ffff67fffff7efffffff7f7ffffff6g124/dg11/dg53/dfffffdg37/6g11/4ffffffdg11/d7f",
  "ffcdg30/7g11/7fff7f7fffffffff5fffffffff7g12/7g52/dg17/dfff7f57fffffffdffdfffff4g13/cff",
  "fdfdfffeg41/cfcfff5f7fff7fffffff6fff6g11/7f4f7f5g12/74fff4fefffeg12/eedffeffffffeg11/6",
  "fffffeff7f7efdff5g12/eff7ff77fff6ffffff6ff7ffffffff7ffffffeg13/7ffeeg10/eg11/7fffff6ef",
  "7ff6eg11/ef7g39/dg13/7g31/5fff7f5fdfffdfffffdfffffff7fffff7g10/66g11/dg23/ddfffffffffe",
  "g11/6fffffefdfffe5g11/6ffffefffff7fdffff5f7ffeg12/cfffffeg16/ecdfffffffffeg11/7fffffee",
  "ffff64fffffff7fff6f7ffefffff75dffffff7f5ffffffffdffefffff5fffffefffffffff7g34/d7ffffdf",
  "f5g27/7f6f6f7g15/eg45/4fffffdf6fff5fffffff7fff4f7f7fffffffffefffeg19/efffeg57/7f7fffff",
  "ff7f7fff6fffffff7g10/dffcfffffcg23/eg23/cffffffffdffdfff7fdg19/4fffcffffffeffffc7ffffd",
  "fcfffeg41/c7ffffde4fffdfffffff6fffe67fffffdffff"]

/-- Packed bitset 39 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask39 : Nat := sunMask% [
  "ffffff6g104/7feg41/eg23/efff7fffffff7g23/6g131/7g53/7g11/7g24/6g59/eg29/7g40/eg17/eg66",
  "/7g59/7g22/7g21/7f7g69/7f7g29/7g54/eg344/7g11/7g25/7g87/7ff7g16/eg23/eg41/efffff7g17/7",
  "g11/7fff7f7g23/eg17/effffffeg11/6ffffffff7f7fffff7g23/6ffffff6g11/7g35/eg11/7fffff7ff7",
  "g17/7g89/7f7g96/7g152/7f7g17/7fffffeg45/7fffffff7g137/eg23/eg59/7fffffffff7g11/7g43/eg",
  "23/eg15/7g25/eg12/7g10/eg41/e7g23/7g11/"]

/-- Packed bitset 40 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask40 : Nat := sunMask% [
  "ffffff6g35/eg68/7feg41/eg23/eg35/6g131/7g53/7g29/7ffffff6g59/eg88/eg66/7g104/7f7g17/7g",
  "15/7g35/7f7g29/7g54/eg308/7g35/7g11/7g133/eg23/eg41/eg23/7g11/7fff7f7g12/7ffff6fffffeg",
  "12/effffeg18/efffffeff7f7g29/6g270/eg56/7ffeg35/eg11/eg32/7g23/7f7g17/7fffffefffffffff",
  "7g35/7g145/eg93/7g11/7g19/eg23/eg23/eg15/7g25/eg12/7g10/eg41/e7g23/7g11/"]

/-- Packed bitset 41 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask41 : Nat := sunMask% [
  "ffffffeg18/eg53/cfffdg27/7g35/7g35/7fff5dg23/dg112/7g21/7g47/dfffff7fffff5fffff7ffffff",
  "f7fffffffff7feffffeg18/eg40/eg12/cg23/dg30/dffeg17/eg23/dfffff7g17/efff7fffffff5ffffff",
  "f7g81/7g21/7f7g33/7g34/d7f5ffdff5g15/7ffffdff7g287/dfffffdg49/cffffffdg16/cg177/5g17/d",
  "fffffeg41/cfefff5f7g11/efff6g11/7f5f7f5g19/efffeg13/edffeg18/effffffff7f7ffdff5g15/7ff",
  "fffff6ffffffeg36/eg35/eg11/ef7g39/dg13/7g31/dfff7f5fdfffdfffffdfffffff7fffff7g10/e6g11",
  "/dg23/ddfffffffffeg11/eg12/5g24/dg114/7f7g17/5fffffefffffffff7g34/d7ffffdff5g31/6g63/d",
  "fffffdfefff5g11/4fff7fffffffffefffeg81/7f7fffffff7f7fff6fffffff7g43/eg23/eg15/7g21/5ff",
  "fcg17/dfdfffeg47/df5g17/7g10/"]

/-- Packed bitset 42 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask42 : Nat := sunMask% [
  "ffffff6fffffeg61/dg36/7fdg17/dg15/7fffffffeg59/4g131/7g53/7g29/7ffffff6g89/eg28/cfffff",
  "fffdg20/eg24/eg34/cg77/7g33/7f7g11/dfffff5g50/d7f5fffffdg15/7g31/eg72/eg196/dg251/cg23",
  "/eg47/dg17/7g11/7fff7f5g12/7ffff4g20/dffeg24/eff7f7fffffdg12/eff7g14/6ff7ffffffff7g20/",
  "7g32/7ff7g17/7g91/5fffffdg68/dfffffffffeg164/7f7g11/efffff7fffffefffffffff7g34/d7fffff",
  "ffdg27/7g73/dfffffdg11/7fff7g13/eg81/7g11/7g11/7g13/cg29/eg39/7g25/cffffffefffff7ffffd",
  "fffffeg47/dg18/6g11/"]

/-- Packed bitset 43 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask43 : Nat := sunMask% [
  "6666f754f4577ff5557f64454464efffffffcceccf64656775755dg12/cdedddffffffc46cd54f656f5575",
  "7d4664c56ff66766666e54644475f5555f55556676efffffffccfcec644544755d7df55575ffffffcdcddc",
  "f4f4544544cd4f44444444eccccdcc6ff66666f766f4f564d5f5d55ff54446f5cfffffffeeffee64f74475",
  "f55d44f564ffffffcdfddff4f5f4f4f5f54ff54444fd6f44f7c5ffffff7f77777f7777fffff77f77ff7f77",
  "g16/77777f7f7f7ff777g18/7f77f7ff7f777f77777ffff77ff77766fe66546c44ffffff7f7d55666eefff",
  "ffffeeeeee64fdf4757d5d4c6ce4ffffffcdedddf4fc44446cd5ffffff446c66466cc4ffffff666e66df6c",
  "6477ff775fff64cf6ceg13/ecfdec757d7d446c64fffffffdfdfefffcf4446ce75f7ff5ccecfc6f6eef6ff",
  "e66666ef6766e6ef7ff7fffeeee676effffffffefeeee666f667f7f7feeeeeeffffffefeffff6fe6666fee",
  "7fffffff66e66666ee66ffe66fe6667fc4444fdf555ffccccfc44cffffffffefcccfc4544fdd55dg13/dfd",
  "dcfcf444fceccfff4444fec4e4ff6fc6fff666ffffff54ccf45ff575dfceec5555ffffffffccccec6f4564",
  "f555fd464c64ffffffefeffef4f6644444e54f446455577d4444e56ff66ff666f654445477f7777f6776cc",
  "ccdg13/744554755d5f44447cffffffcdcddfffffff66e6f75f4454f4f5744444dc7ff776f66666f44f4cf",
  "5f555fff444g14/eeeef54544f5555ff55f75ffffffffcddcf4f446fc44c5ff444cf44c6ff444c4fff6e66",
  "6666656c4645ff775ffffff4644efffffffceccec66456f77557df64464ffffffefeffef6f4644744e74f5",
  "4645754765775f56fff6f77777756446455f5755f44444444cfffffffcccccc6445cc75ffddg12/cdcdfcf",
  "4f444ffffff4f4444666666445ccf6ff666e6f766f5ff7555f7555ff74444ffefffffffccffcc65f74475f",
  "75d44f664ffffffcdfffcf4f64f56f6cfcff64466f666f4f6c46ff6666f67667e67f677ff777f6f6eg12/e",
  "eefee6667ff7f7f7f6667f6ffffffffeffff6f76677fff76f7766666f666ef7e66ff7666666fef666ff55f",
  "5f77f66fe5f55ffffffffccccfcfccdfe755ffd5444f4ffffffcdcdfcf5f5f544cffdg12/5444fffff6f6e",
  "feefeffcdccfffdddffeeefefccefffffffffcdcdefcdccfffdddefccecffffffefcffcffffffffeeefefc",
  "fccefccfcefcecceffeee666666566444ffffff5ff45444ffcfffffffcceeccf57555fffffffceeecfffff",
  "fcdfddfffffff6464c54f64ff5575754465c46ff666f66666f44444f5f555ffccccf666cffffffffcccccf",
  "dffccf7777ff44464fffffffdcdfcf4f4f4ff44c5ff4444f44464fffffffff66g217/6666f6ffffff55fdf",
  "55f75f5ccccffffffffccdcfc6445f67575fd444ff4ffffffcdcdfcf5f5f54ffff54f4ff4ccccfc4444f46",
  "ff6f66ff6665ff4f45fff557fff6fcfffcfffffffcffccc6ff7667ff7fffffc74ffffffcffddcfff4c44ff",
  "6c55ff5554ff464cffffc6ff6f6ffffff55c44475f5557fe66645c5cfffffffddcccefffffff5d5dd45c66",
  "4ffffffefeffef5f4455dd5f56fd4f445c46c4de4c46ff666"]

/-- Packed bitset 44 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask44 : Nat := sunMask% [
  "6666f754f4577ff5557f64454464efffffffcceccf64656775755dg12/cdedddffffff446cd54f656f5575",
  "7d4664c56ff66766666e54644475f5555f55556676efffffffccfcec64454475557df55575ffffffcdcddc",
  "f4f4544544cd4f44444444eccccdcc6ff66666f766f4f56455f5d55ff54446f5cfffffffeeffee64f74475",
  "f55d44f564ffffffcdfddff4f5f4f4f5f54ff54444fd6f44f7c5ffffff7f77777f7777fff7f77f77ff7f77",
  "g16/77777f7f7f7ff777g18/7f77f77f7f777f77777ffff77ff77766fe66546c44ffffff7f7d55666eefff",
  "ffffeeeeee64fdf4757d5d446ce4ffffffcdedddf4fc44446cd5ffffff446c66466cc4ffffff666e665f6c",
  "6477ff775fff644f6ceg13/ecfdec757d7d446c64fffffffdfdfefffcf4446ce75f7ff5ccecfc6f6eef6ff",
  "e66666ef6766e6ef7ff7fffeeee676effffffffefeeee666f66777f7feeeeeeffffffefeffff6fe6666fee",
  "7fffffff66e66666ee66ffe66fe6667fc4444fdf555ffccccfc44cffffffffefcccfc4544fd555dg13/dfd",
  "dcfcf444fceccfff4444fe44e4ff6fc6fff666ffffff5444f45ff575dfceec5555ffffffffccccec6f4564",
  "f555fd464464ffffffefeffef4f6644444e54f446455577d4444e56ff66ff666f654445477f7777f6776cc",
  "ccdg13/74455475555f44447cffffffcdcddfffffff6666f75f4454f4f5744444dc7ff776f66666f44f4cf",
  "5f555fff444g14/eeeef54544f5555ff55f75ffffffffcddcf4f446f444c5ff444cf44c6ff444c4fff6e66",
  "666665644645ff775ffffff4644efffffffceccec66456f77557df64464ffffffefeffef6f4644744e74f5",
  "4645754765775f56fff6f77777756446455f5755f44444444cfffffffcccccc6445cc75f7ddg12/cdcdfcf",
  "4f444ffffff4f4444666666445ccf6ff66666f766f5ff7555f7555ff74444ffefffffffccffcc65f74475f",
  "75d44f664ffffffcdfffcf4f64f56f6cf4ff64466f666f4f6c46ff6666f67667667f677ff777f6f6eg12/e",
  "eefee6667ff77777f6667f6ffffffffeffff6f76677fff76f7766666f6666f7e66ff7666666fef666ff55f",
  "5f77f66fe5f55ffffffffccccfcfccdfe755ffd5444f4ffffffcdcdfcf5f5f5444ffdg12/5444fffff6f6e",
  "feefeffcdccfffdddffeeefefccefffffffffcdcdefcdccfffdddefccecffffffefcffcffffffffeeefefc",
  "fccefccfcefcecceffeee666666566444ffffff5ff45444ffcfffffffcceeccf57555fffffffceeecfffff",
  "fcdfddfffffff6464c54f64ff5575754465c46ff666f66666f44444f5f555ffccccf666cffffffffcccccf",
  "dffccf7777ff44464fffffffdcdfcf4f4f4ff44c5ff4444f44464fffffffff66g217/6666f6ffffff55f5f",
  "55f75f5ccccffffffffccdcfc6445f67575fd444ff4ffffffcdcdfcf5f5f54ffff54f4ff4ccccfc4444f46",
  "ff6f66ff6665ff4f45fff557fff6fcfffcfffffffcffccc6ff7667ff7fffffc74ffffffcffddcfff4c44ff",
  "6c55ff5554ff464cffffc6ff6f6ffffff55c44475f5557fe66645c5cfffffffddccceffffff75d5dd45c66",
  "4ffffffefeffef5f44555d5f56fd4f445c46c45e4c46ff666"]

/-- Packed bitset 45 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask45 : Nat := sunMask% [
  "7ff7g20/766g16/dffffff7g15/dg17/7ff7ff5f77ffdeefff7ff7f7g108/effffff7g16/e7g16/effffff",
  "7ffffeg18/5g22/eg17/7f7fffffffff7f7fff7f7g23/7fff7g37/7fffffffff7fffffeffffefeeefeg12/",
  "eeeeg15/dfdfcfffffdccfdffffffffdffffffcfdfcg12/dffdg19/6fffef7ffffff7ffff7eg17/edfdfcf",
  "ffffd4cfdg17/dfcffffff7ffff7dffdfdffffff6g11/76fefeg13/76g23/7fffeeg36/7fffffeeffeffff",
  "6fff7f7ff67f6g13/cddg25/dg15/dfdfef7f6fffffffff5f5fff5f5ffeffffff7g115/7fffffeffffff7f",
  "7fffecdg17/dffef77g15/dfdg15/5ffff7fffff7cddfff7ffff6fffffeff6ffeg32/effefd5g18/dfffff",
  "5fefffffffff5fffffffffefeg14/7fe6f6g12/efcdg14/efcdfffffffdfff7g19/7ffffffcff5ffdfd5f7",
  "dffdff6fffff7fffff766ffeffffff7f7ff6656g16/ddffeg18/dfdffdf7fff7ffffff6g11/ccdfffeffff",
  "efff7fff7g13/7g25/ef5fffdfdf7g13/dg15/7fefff7fffdfefffff7fefff7f6g38/eg10/ef7g15/6f7f7",
  "g11/7fffff7fefffffff7ffeff6ffff77g16/55g15/dcdfff5dffdfef7g15/5f5fdg18/deccfffffff7fff",
  "effffeffefffffffffeg20/efcffcfffffdg14/dffdg21/dfdeffeffeffffeg21/7g21/dfdg46/75fdfdfd",
  "g16/7ff7g13/6g21/cf7fffffeg12/dffdfffff4g11/4ff7g339/6ffff6fffefeg12/eg17/eg14/dg11/df",
  "ffffff6ffffffdffdf7fffdf7ffffff6ffffeg108/"]

/-- Packed bitset 46 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask46 : Nat := sunMask% [
  "fff7g340/7fff7f7g23/7fff7g37/7g60/dffffffffdffdffffffffdg23/dffdg38/eg17/eg11/eg47/eg1",
  "16/7f7g47/dg15/dfdfff7f7g15/5g127/7g12/7f7g74/7cfdg53/efffffdg18/dg29/eg17/eg14/efeg15",
  "/efcdfffffffdfff7g26/cfffffdfd7ffdffdffefffff7g65/dffffdfffff7g18/dg14/7g53/7g13/dg27/",
  "efffff7fffff7f7g51/7g17/7f7g27/7ffeff6g40/ddffffdffdfff7g19/dg18/dfdcfffffff7fffeg38/e",
  "fcffdg20/dffdg24/effeg53/dg53/dg55/dg20/dffdfffff5g14/7g396/dg19/7g15/dg122/"]

/-- Packed bitset 47 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask47 : Nat := sunMask% [
  "fff7g21/6g17/dg43/7fffff7fffeg125/7g17/7g23/7g64/7f7fffffffff7f7fff7f7g23/7fff7g37/7ff",
  "fffffff7g48/dfdffffffffdffdffffffffdg23/dffdg19/7fffeffffffff7ffff7eg17/edfdfdfffffd4g",
  "22/dffffff7g17/6g11/76feg15/76g23/7fffeg37/7fffffeeffeffffffff7f7ff6ff7g41/dg15/dfdfff",
  "7f7g15/5ffffeffffff7g115/7g12/7fffffeeg23/77g15/dfdg26/7cdfffffffff7ffffffffeg35/effff",
  "ddg18/dg17/dfffffffffefeg14/7fe6f7g12/efeg15/efcdfffffffdg23/7ffffffcff5ffdfd5f7dffdff",
  "6g11/777fffffffff7f7ff7fd6g50/7g18/efdfffeffffffff7g45/5fffdg17/dg15/7fffff7fffffeffff",
  "f7fffff7f7g69/7f7g27/7ffeff6ffff77g16/55g15/dddfff5fffdfff7g19/dg20/dcfffffff7g42/efff",
  "fdg23/dg24/effeffeg48/dfdg51/dfdg16/7ff7g13/6g21/df7g18/dffdfffff5g14/7g339/effff7g18/",
  "eg32/dg29/dfffffdf7g120/"]

/-- Packed bitset 48 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask48 : Nat := sunMask% [
  "7ff7g20/7g18/dg40/7ffffffff7ffffffff7ff7g110/eg23/eg17/eg11/eg41/eg31/7fff7f7g23/7g41/",
  "7fffffffff7fffffeffffffffeg14/eeeeg15/dfdfdffffffddfdg17/dfdg12/dg60/dfdfdfffffd4dg19/",
  "dfdffffff7ffff7g12/6g116/7f7g47/dg15/dfdfff7f7g11/5fff5f5ffeg122/7g14/7fffffdg68/7cddf",
  "fffffff7g44/efffff5g18/dg27/efeg17/eg14/efeg15/efcdfffffffdfff7g19/7ffffffcfffffdfd7f7",
  "dffdffffffff7g23/7f7g16/dg27/dfffff7g33/7g17/7g27/5fffffdf7g13/dg25/dfefffff7fffff7f7g",
  "69/7f7g11/7fffff7g12/eff6g39/dddfff5fffffef7g17/5fdg19/edcfffffff7fffeg38/efeffdg20/df",
  "fdg21/dfdeffeg29/7g21/dfdg87/6g21/df7fffffeg12/dffdfffff5g11/5ff7g339/6g23/eg17/eg14/d",
  "g26/dffffffffdffffffff6g113/"]

/-- Packed bitset 49 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask49 : Nat := sunMask% [
  "fff7g39/dg49/7g11/7f7g115/7g17/7g102/7fffff7g23/7g41/7g20/eg19/eeg16/dfdfcfffffdfdfdg1",
  "7/dfcg35/6fffeg13/7g19/dfdfcfffffdfdfdg17/dfcg11/7g25/7fefeg38/7ffffeg36/7fffffeeg11/7",
  "f7ff67f6g41/dg15/dfdfff7f6g11/5fff5ffffeg122/7g20/dg17/dffeg41/7fffff7fddffffffff7ffff",
  "ffff6g35/effeffdg18/dfffff5feg21/eg16/e6f6g14/cdg16/effffffffdfff7g19/7g14/d5f7fffdg15",
  "/77g16/77g16/dg53/cdg12/7g43/ef5fffdfdf7g13/dg17/efffffffffefffff7fffff7f6g69/7f7g11/7",
  "g21/6ffff77g33/dcdfff5fffffef7g17/dfdg19/eccfffffff7fffeffffeg38/cg23/dg27/eg51/dfdg47",
  "/5fdg20/7ff7g13/6g21/cf7fffffeg12/dffdfffffeg11/4ff7g344/6fffffeg45/dg11/dg37/eg108/"]

/-- Packed bitset 50 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask50 : Nat := sunMask% [
  "6ff7f77ef7g14/4df5g14/edfdff7ff5g14/cffdffffffffccfdfdffffff7ff5ffeff7f76ff7f766f6ff7f",
  "66ffffffff5fdfff667g16/ddfff777ffff777ffffffffcdeffffcf6ffdddfffdfffff4f4effefefff6ff6",
  "ff67f7fefff7feffffff5ffff4c7fdg14/edfffcffffff6ff7ffffffffcdfdfffdfdg14/4ffdffe7f7f7ff",
  "ffff7ffff77g11/7f7fff7f7g21/7f7fff7g37/7ff77ffff77ffff766fff67f6efeg12/666g21/7d7dfd6f",
  "6fffffffffcdedfffffcf4ececfdffffff4f6cf667fff6ffffff66fff6g12/5ffff5cg17/ecfdfc75fdfd6",
  "7g19/ef6ccfcffdffff5fffefe6ffeff6ffeff76feff76fefeg12/676g21/7f7fffefeg16/efef6eefeg10",
  "/6efff76ef66ffffffff6f7fe67feffffffffcffffdddg21/dd5fdg15/dfcfef6f6feecfffff6f4ffc4fff",
  "f6ff6fff6f6g109/6f6f67776feffffff7ffff6ccddg15/cddfe755dg14/cdddffffffffeefeffdff6f7ff",
  "ffffeffefe7ff7f6fffffffeeg14/dg19/dedfcfdddg17/dfcfffcfefffffffffdg10/eefeg12/7fe6feg1",
  "2/4f45g14/efefff7f55fdff67g17/cf7dfddffdff5ff5f54f67ff7f7fffffff7ffff7777ffffffff7f4ff",
  "46575g15/efffcg19/dddfdfefefeffffffeff6f4ffffff677fff6ff6f6f6f7f7g17/4g23/cf7f7fdg17/c",
  "fef6fffefeg11/6f6f7f6f6fffff6fff7f6fefffeg31/eg29/ef7f7fffffffff7f7fffffffff7f6fff7f66",
  "6f6fff777ffffffff7f6fff5f55g15/ccdff75fffd7767fffffffffdedfffdfdf5cfcffdg14/66fffff6f7",
  "g27/dg17/dfdfffdfdg17/dg17/dg21/ef7f766g13/5g19/dfdfdffffffffeg10/dfdfffffffffdecfdfff",
  "cffff7df5fffffffff6f7g432/eff6f6fff6feg12/eg17/effffefff7g14/effdfffff4ffeffefffff5f7f",
  "ffdf7fffffffff6f6g24/cdg23/5f7fdg12/effffffdf6f5ddfffdeff6f65ff6ff6ff6fffff6ff"]

/-- Packed bitset 51 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask51 : Nat := sunMask% [
  "fff7g21/dg17/dg49/7g230/7fffff7g11/7fffff7g77/7fffffeefff67f6ffeg12/666g24/dffeg11/dff",
  "ffffffdf6g12/5f7dff6g12/efff6g12/5ffff7cg17/ecfffcf5fdfdeg22/6ffffffdg17/6g11/76fffeg1",
  "3/76g23/7fffeg37/7ffff76effeffffffff7f7ff6ffeffffffffdffffddg24/dfdg19/ef7f6fffffffff7",
  "fffffdffff6ffffff7g111/ef6f677fffeffffff7g30/77g15/dfdg27/effeff7ff7f6ffffffffeg35/eff",
  "effddg17/dfdg15/dg10/eeg14/7feffeg12/ef45g14/efeffffffffdg23/7ffffffdff5ff5f55f77ff7g2",
  "6/7f5ff6fd75g19/eg20/ddg14/eff7ffffffffefffffeffffefefff7g41/df7fffdg17/dg23/7f7feffff",
  "fff6fff7f6g37/eg29/ef7f7g21/7ffffffff6ef6fff77fffffffff7f7fffff5dg15/ccffff5fffdfff7g1",
  "5/dfdfdg20/66fffffff7g27/dg19/dfffdfdg17/dg79/dg48/7ffdg444/effff6fffffeg12/eg22/eg39/",
  "dfffffdf7g11/6g108/"]

/-- Packed bitset 52 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask52 : Nat := sunMask% [
  "eff7g20/eg17/effffffff5g14/cffdg23/5fffff7fffff7ffeff6ffff6fffffffffdg25/dfffff7fffff7",
  "7ffffffffcfeffffff6g14/dg14/6g218/e6fff6ffeg42/dffef6fffffffffcfedfffffcfeg12/df6cffeg",
  "29/dffff5eg17/ecfffcf5fdfdeg22/6g11/5fffffeeg12/7fffff6g18/eg23/7fffefeg16/efef6g14/6f",
  "fff76eg11/6f7fe7g11/dffffddg24/5fdg19/ef6f7g11/5ffdg124/ef6fff77g14/7g25/5ddg16/ddg17/",
  "6f7fffffffffefffff7f7ffffffffeg35/effcg23/cfffffeg20/eeg16/eg15/efcg15/efffffff5dg23/c",
  "g11/5ffdf54g15/7g23/dg21/eg20/ddfffffefefffffffff6f7ffffffeffffffffefefffff7g17/dg23/d",
  "f7fffdg17/cfeg19/ef6f7fffffffff6fff7f7g67/ef7f7g11/7fffffffff7fffff7f7eef6ffff7g11/6ff",
  "fffdg16/ccg11/67g11/dfffdfdg22/66fffffeg55/dg17/dg17/dg61/dg48/7g447/eff6f6g18/eg22/eg",
  "27/4g11/5f7fffdf7fffffffff6f6g25/dg23/5g27/5g12/dg17/"]

/-- Packed bitset 53 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask53 : Nat := sunMask% [
  "fff7f7g87/7g11/7f7g113/efffffeg11/cf7g21/eg80/7fffff7g23/7g41/7g20/eg19/eeg26/dg15/dff",
  "fffdfcg14/effeg17/6g17/5g19/cfffcfffffdg23/6g11/7fffffeg19/7fefeg38/7g26/7g14/6effffee",
  "g11/6f7ff67feffffffffeffffdg27/dg15/dfdfff7f6fffffffff7f5ffffffffeg122/6f7fffeg31/edff",
  "eg41/7g17/7ffffffffeg35/effeffdg18/dfffffdfeg20/eeg16/e6feg14/4g26/dfff7g19/7fffffffff",
  "5ffff54f6g19/777g10/4ffff5g17/eg24/ddg17/7g23/7f7g17/dg23/ef7fffdg17/dg27/efffffff6fff",
  "7f6g69/7f7g11/7g21/6ffff77g10/efffff7g16/ccffff5fffffff7g17/dfdg20/eefffffff7g47/dffff",
  "fdg17/dg79/dg49/dg449/ef6fffefeg35/eg21/dg17/dg19/eg108/"]

/-- Packed bitset 54 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask54 : Nat := sunMask% [
  "fff7f7fef7g41/7g41/7fffff7f7fff7fffff6ffff66g10/dg23/dg12/7g34/4eg11/eg130/7g71/7g20/6",
  "g19/eeg26/dg15/dfffffcfcg17/7fffffeg29/5g19/cfffffffffdf7g21/6g17/eg15/efff6feg40/7g24",
  "/ef6g14/6fffff6ef6fffffffff6f7ff7g16/dg27/dg21/6f7fffffffffefdffffffff7ff7g117/6fef7g3",
  "5/edfffffdg17/ddg17/6g11/efefff7f7ffffffffeg35/eg26/dfffcfeg20/eefeg14/e6g16/cg23/77ff",
  "fff7g17/dg11/5ffff54feg32/4ffffdg42/ddfffffeg11/6fffffffff77ffffffefffff7f7g17/dg25/7f",
  "7fdg17/dg21/6f6f7fef6fffff6fff7f6g69/7f7fffffffff7g11/7f6fff7f6fffefffff7g10/efffffdg1",
  "6/ccg24/dfffffdg22/66fffff6g55/dg17/dg39/efff7feg33/dg25/dg17/cfffffdg449/6fffffeg65/4",
  "g11/5fffffdg11/6feg25/dg27/dg23/5g11/eg18/"]

/-- Packed bitset 55 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask55 : Nat := sunMask% [
  "fff7f7g10/dfff7777g19/d77fffd7f5g18/dg19/df77dg124/7efffdecg11/7f6fdcg14/6ffeef7ff7ffe",
  "ff6g20/4fff5fffffff4ff6ffeg19/77fffffffff7ffffff7g22/7f7ffff77g29/7fff7f7g18/efffdfdg1",
  "3/eeeeg14/efdfcffffddfffdg11/dfffffdccfefcdfffffffffeffeg17/efffcfcg11/6fffcg15/dfdfcf",
  "ffffdfdfdg17/dfcfffcfffffff7g27/e7eg31/7ff6fff7f7ffeffeg24/7fffffff66e66g14/76f7ff64f4",
  "fdfffdffeg32/dg15/dfdfff7f6ffecfffffff7fff4f4ffeg119/7ff7g14/6f7fffdfdg14/ecfdcg31/6ef",
  "f7ffff55fcff74fccfddffffffff7f7eff4f4fffffdffff66g21/676effdfffffff7fffffffffddfffff5f",
  "ffff4cg10/c6ffffcdg15/cfe4fffffdffffffffefeg15/efeffffffdffffeg18/7ffcff7ffffe6ffdff7f",
  "ffffdfffffffff77fff776g10/eeff6fcg15/4ffcg22/dfffff75g11/4ffffffffcdcdg10/7f6fffffffdf",
  "ffdfff777g21/75ef5fffffdf77g12/dg16/44fffffffdfedcfffffffff7f6fff7f6g10/eeg21/7g29/7e7",
  "f7fffffffff7fffff6fffffeffffffff7effff7ffffdg29/ccdfff5fffffeg19/dfdffcffdg13/cccg11/e",
  "ffffcddfffffddffeeffffeg17/effcffffdffffdg10/dffdffffffffeg12/cfcfffedcfffffffffe7efff",
  "6eefffffffff67ff6ffcg14/5f55dfffffffeffeg10/dfffffffff4f4cdfffffff5f57dg20/5f55fdffddf",
  "ffffff6f6g18/ccf7ff7ffcf76fffffffffdffdfffffcffcfc5ffff44f44e6cg339/ef6fffefcg35/effff",
  "fffffdg11/dfffffff6ffffdfffffddg126/"]

/-- Packed bitset 56 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask56 : Nat := sunMask% [
  "fff7g39/d77g298/7g29/7g82/eeeg17/dfdfffffdfffdg17/dfdg14/eg38/7g29/dfffdg17/dfdg11/7g1",
  "29/7f7g63/dfdfff7f7g15/dfdffeg122/7g14/7fffffdg17/cg44/7fffffffdcg53/67ffffdg17/ddffff",
  "f5g23/eg34/eg17/effffffffdg23/7g14/dg40/7g17/dg67/7g17/7g23/7fff5fffffdf7g13/dg25/dfeg",
  "11/7f7g39/7g29/7f7g33/eg39/dcdfff5fffffeg19/dfdg19/cccg11/eg40/effdg20/dffdg21/cfdfffe",
  "g29/7fff7g17/7f7g87/6g21/df7fffffeg12/dffdfffffdg11/5ffeg348/eg59/dg19/dg126/"]

/-- Packed bitset 57 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask57 : Nat := sunMask% [
  "fff7f7g38/7fffff7g40/df7g127/efffffeg11/7g19/7g47/dg36/7g29/7g41/7g20/eg19/eeg26/dg21/",
  "dfcg14/effeg17/eg17/7fffdg15/dfffffffffdfdfdg17/dfcg11/7g129/6f7ffeffeffffffffeg48/dfd",
  "fff7f6g15/4f4ffeg122/7g14/6fffffdg17/cg44/7fffff7fccg14/effeg35/6fffffdg17/ddfffff5g23",
  "/eg16/effeg14/eg17/effffffffdg23/7g14/dff7fffffdg27/efff7fdg15/5g25/dfffff7g21/cdg12/7",
  "f7g43/7g21/dg17/4fffffffffefcfffffffff7f6fffffeg63/7f7g17/6fffffefffffffffeg39/dcffff5",
  "fffffeg19/dfdg19/cccg11/effffeg11/eeffffeg17/eg12/dg13/dg21/cfcfffefcfffffffffefffffeg",
  "11/eg21/5g47/5f5fdg37/6g23/7fffffcg12/dffdfffffeg11/4f76ffeg339/ef6fffefeg45/dg158/"]

/-- Packed bitset 58 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask58 : Nat := sunMask% [
  "fff6f7fff7fffff7fffffff5g22/6ffdf75g28/efffffffffdf77g124/76efff7feg11/df6ffeg14/6ff6g",
  "10/76g16/5f5g10/7cfcff6fffffefffffffff7f7ffff77fffffffff7fffff7g23/7f7ffff77g27/7f7fff",
  "7f7g17/66ffff7g12/5feefeg23/5dffffeg10/dfdfffd4cffeg10/eeff6ffffeeg29/5ff6g16/cffffff7",
  "ffdf7g21/6ffeeffff7ffffeeffeg14/6ef7fffe7eg38/7f7fffffeg16/e6efffeeffffffff66e66ff7ff7",
  "ffffffff66f7ff6ffefffdfdffeeffff6fcg23/5dg13/dfdfdfff666ffeeefff6f6fffefe4ff6fe6g116/6",
  "6f6ffff7efff7f7g25/ecfdg33/efffff4f5dfffffff766feffffffff6ffeff6f7ffff5fdfffeg22/6f6ff",
  "fd77fffff7g12/dfff44g21/eefeg14/e67eg14/4feg17/6fffd77dfff76g16/df7ffffffff7fecff55f7g",
  "14/7f7ffff67ffff5ffff4ffff7g23/dg17/dddfffff64fffffffff4f4ff66e6ff77feg10/7f6fffffffff",
  "7f5fffffdg19/7ff5ff7f7fdg17/dg16/5cf6f676f7fef6fffffffff766fff7fffffff7fffffeg51/766g1",
  "1/efffffeffffe6ffffffff66ffff77fffff5f7ffeeffff5g16/ccffff5fffffff7fffffffffdfdfdfffff",
  "fffeg16/766g54/dfffffddg17/dg21/dfdg15/e6ffff67g10/effffffcg14/5ff5g20/dfdg11/eeffffff",
  "ff5fd7ffff7g443/666fffefefffff7g10/cg17/7g11/7g16/4dg11/5ffffe6g30/5ffeff6ffcfcg23/ddf",
  "7ff7g17/45ffffffffdffcfddfefffefefffffff"]

/-- Packed bitset 59 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask59 : Nat := sunMask% [
  "fff7f7g85/df7g125/7fefffffeg11/dg67/dg36/7g29/7g41/7g20/eg19/eeg26/dg15/dfffffdfcg14/e",
  "ffefffffeg29/5g19/cfffffffffdg23/6fffefffffffffeg25/efeg38/7g40/66eg17/6f7ff6ffefffffd",
  "ffeg32/dg15/dfdfff7f6ffeeg10/eff4ffeg122/7fffffeg31/ecg35/eg17/effeg11/eff6g35/6fffffd",
  "g24/5g22/eefeg14/e6feg14/cg26/dfff7g19/7g14/55f7g21/7g10/dffff7g23/dg19/dfffff7g35/7f7",
  "g11/dfffffdg25/7fffdg17/dg17/cfffffffffefefffffffff7f6fff7g65/7f7g17/efffffefffffffffe",
  "ffff7g11/eg22/ccffff5g30/eg17/eeg79/dg39/efffff6g33/5g25/dg11/efffffffff5fdg449/6f6fff",
  "efeg63/7g140/"]

/-- Packed bitset 60 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask60 : Nat := sunMask% [
  "fff7f7fff7g41/7g39/df7g250/7fffff7g59/7fffff7g20/eg19/eeg26/dg15/dfdfffdfcffeg20/eg29/",
  "5ff6g16/cffffff7ffdf7g21/6ffefffff7fffffeffeg15/ef7fffeg40/7g40/e6fffff7ff7fffffffff6f",
  "7ff7ffffffffdffffffff7g26/dg21/7f7fffeffff7ffffffffdff7g120/6feg11/7g25/ecg35/efffff4g",
  "11/effeg11/eff6ffffffffdg26/efffffd7g19/dfff4g22/effeg32/cg65/dg35/4g47/ddg28/7g12/7f7",
  "g11/5fffffdg19/7g27/dg19/ef6f6fffff7fffffffff7f6fff7fffffff7g57/7f6g11/eg11/6fffffffff",
  "efffff7fffffff7ffefffff7g16/ccg22/dfdfdffffffffeg17/6g62/dg17/dg39/efffff6g33/5g23/dfd",
  "g11/efffffffffdfdg449/7g71/5g49/5fffff6g29/dg23/dg11/cfdg16/"]

/-- Packed bitset 61 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask61 : Nat := sunMask% [
  "fffffffff7fffff7fffffff7g22/6ffff7g39/df77g149/eg28/76g16/5g12/7ffdff6g22/7g10/7g36/7g",
  "28/7fffff7g40/eefeg24/dg15/dfffffdccffeg20/eg29/5ffeg16/dffffff7ffdf7g21/6ffefffff7fff",
  "ffeg25/7g39/7f7fffffeg17/7g15/6f6eg20/6ffffffdfdffefffffefdg23/5dg13/dfdfdffffffffeeff",
  "ff7f7fffeffcff6g132/7f7g25/ecg41/5g11/6ffeg14/7f7ffff5fdg32/d77g18/dfff44g21/effeg32/c",
  "feg17/eg11/eg33/dg24/67ffffdffff4g48/dfffff67g15/7f7fff7g26/5fffffdg19/7g27/dg19/ef7f6",
  "g21/7fffffff7g58/eg24/7g21/df7ffeg22/ccffffdg17/dfdfdffffffffeg17/6g61/ddg17/dg45/6g33",
  "/5ff5g20/dfdg12/effffffffdfd7g473/cg46/5dg11/dfffffeg39/cfcg23/dg23/cg15/dfefffeffffff",
  "fff"]

/-- Packed bitset 62 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask62 : Nat := sunMask% [
  "f40005f4040dff0005f42fa5f62ff7fffffffc809fffef67f6000dffffffff1ffdf40007fd1135ff888dff",
  "fffffc444ff57447f4800ff40004ff060dff800ff48fa4f40f2ffffffffc1015fc8f8cff2227ff6276ff0f",
  "04ffa88cfcf107ff999dfffffffc00fff5f406f58006f44444ff140dff0404feafaef40f06fffffffe2626",
  "f48ff4fffffffff666ff0f04fffffffc152fff8c8cff4444fc440ff7a6a7f4840cf62af6f48cfdff08f4f4",
  "0ffff66ff6fffffffc08f4f6affef4f8f4f72af6ff0ff4f408f4fc1af5ffcffcff59f7fc08f4f52cf7feaa",
  "f6f4a024f4a40g14/42f06fffffffe200effffffff3115f72266ff2f26f42004ffb88dffaf8cff6044fd31",
  "15f56406f4a004g14/0314fcffe4f40f06fffffffc0f04f4ff84f40104ffffffff0f14f42104fc5545ff89",
  "8cff4144feafaef52506f48114f62226f6666fff2626f62fa6f62f26fffffffeaaaef6af26f73337ffaaee",
  "ff6f66f7f777fe7667ffbbbffffffffe2226f726f6fffffff40425f62f2fff0005f48fa5f50f0ffffffffc",
  "0105f6af27fc989df7f26fff1f05fffffffe1205ff888dff4045fc8f8df52407f48805g109/404fcf464fd",
  "ff04f4f4fff4g13/e2ffff48ffcf484f5ffffffff0ff4fc8cfffd15f5ff8cfcff46f4fc04f4f524fef7f7f",
  "7f62c44f4240dff2414f42faff4ff46fffffffc2404f4af04f4a424f72666ffff05f42f04fc3445g19/564",
  "46f4fc8ffff1fcf4246dff3f3df4ffacf40f2efffffffc012cf48f2ef4002cf7266efffffff4222cff557d",
  "fff9bdff55fdfc10acg14/5f55ffffffff0004ff4fe4ffff3fffffffff2f44ff8f8cff0204ffaaeeff0f04",
  "ff0104ffb227ffffffff4044ff1004ff2506ff8004f61085ffffffff10a4f71fadf63f86fffffffe9184f7",
  "9f9ff61494f732efff5f84f61f84fe14cfff988efffffffe10e6f73ff6f6b184f58024f4860dff9115f48f",
  "a4f6aff6fffffffc8004fcaf04fff88cf7f266ff8f24fc888cfeb227ff888dffd0f4fffffff5a466ff8004",
  "f4040fff159fff040ff62faff41f1ffffffffc040ffc8f0ffffffff7276fff0f0ff4f40ffc1c3fff8f8fff",
  "f45ffc040ff5245ff4841ffffffffd9d9dff999fffbfbffd9fbffffffffd99fdfdff9dfd99ddffbbffff9f",
  "bffd9fbdff999dfff9fdffd9ddfd999dffffdfffdddff40c0ff40c0fff2ffffcffag14/e2a2ff48f0fffff",
  "fff72affff0f0ff4080ffc180fff888fff4c6ffc490ff52c0ff4880fffffffffc44fffa23ffffffff6af27",
  "fffffffcf004f48f0cfffffff7a266ff9f04ffc00cfd988dff888cfff175fd8004fffffff48006f400f6f4",
  "06ffff00fcf40ff4f40ff6fffffffc00f4f48ff5f480f4f72ff7ff0ff4f400f5fc10f5ff88fcfffffffc20",
  "f5f52ffff5c0f4f6f226f4f4cdfff226g19/df88cf4ff54f4f004f7fa76fffff4f4f004fcf88dfff88cfff",
  "244fcf88cfff406fcfa8cf680f4fe8cfdff11f5f60ff4ff0ff6fffffffe0ffefe8ff4fff8fcf722f6ff0ff",
  "4f751f5fe14f5ff88ffff40f4fe20f4f735f7f680fcf4310ff4050fff898ef40ffefc9f0eg13/6af3ef40f",
  "0ef72b6eff0f0ef4298efc554fff898efff15ffc0b1ffffffffc858efd8f8cffffffff8f44f51fa4f50f46",
  "fffffffd4ff5fd8ff4f52f05ffffffff8f8cf73f26ff1f85ffcfccff4f44fd4f04f52f0ff7ef26"]

/-- Packed bitset 63 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask63 : Nat := sunMask% [
  "f40005f4040dff0005f40fa5f62ff7fffffffc001fffef67f40005ffffffff1ff5f40007fd1135ff888dff",
  "fffffc444ff57447f4800ff40004ff060dff000ff40fa4f40f2ffffffffc1015fc8f8cff2227ff2276ff0f",
  "04ffa88cfcf107ff999dfffffffc00fff5f406f58006f44444ff140dff0404feafaef40f06fffffffe2626",
  "f48ff4fffffffff666ff0f04fffffffc152fff8c8cff4444fc040ff72627f48404f62af6f40cfdff08f4f4",
  "0ffff62ff6fffffffc08f4f6aff6f4f8f4f72af6ff0ff4f408f4fc1af5ff8ffcff59f7fc08f4f52cf7f6aa",
  "f6f42024f4240g14/42f06fffffffc2006ffffffff3115f72266ff2f26f42004ffb88dffaf8cff6044fd31",
  "15f52406f4a004g14/0314f4ffe4f40f06fffffffc0f04f4ff04f40104ffffffff0f14f42104fc5545ff89",
  "8cff4144feafaef52506f48114f62226f6666fff2226f62fa6f62f26fffffffeaaaef6af26f73337ffaaee",
  "ff6f66f7f777fe7667ffbbbffffffffe2226f726f6fffffff40025f62f2fff0005f40fa5f50f07fffffffc",
  "0105f6af27fc989df7f26fff1f05fffffffc1205ff888dff4045fc8f8df52407f48005g109/404f4f444fd",
  "ff04f4f4fff4g13/e2ffff48ff4f404f5ffffffff0ff4fc8cfffd15f5ff8cfcff46f4fc04f4f524f6f7f7f",
  "7f42404f4240dff2414f42faff4ff46fffffffc2404f4af04f42424f72666ffff05f42f04fc3405g19/564",
  "46f4f40ffff1fcf4042dff1f3df4ffacf40f2efffffffc012cf48f2ef4002cf7226efffffff4222cff557d",
  "fff9bdff557dfc102cg14/5f55ffffffff0004ff4fe4ffff37ffffffff0f04ff8f8cff0204ffaaeeff0f04",
  "ff0104ff3227ffffffff4044ff1004ff2506ff8004f61085ffffffff10a4f71fa5f61f86fffffffe1184f7",
  "9f9ff61094f732efff1f84f61f84fe108fff988efffffffe10a6f73ff6f6b184f58024f4860dff9115f48f",
  "a4f6aff6fffffffc8004f48f04fff88cf7f266ff8f24fc888cfeb227ff888dffd0f4fffffff5a426ff8004",
  "f4040fff151fff040ff62faff41f1ffffffffc040ff48f0ffffffff7276fff0f0ff4f40ffc143fff8f8fff",
  "f45ffc040ff5241ff4841ffffffffd9d9dff999fffbfbffd9fbffffffffd99fdfdff9dfd999dffbbffff9f",
  "bffd9fbdff999dfff9fdffd9ddfd999dfdffdffddddff4080ff40c0fff2ffffcffag14/e2a2ff48f0fffff",
  "fff72affff0f0ff4080ffc180fff888fff4c6ffc090ff52c0ff4880fffffffffc44fffa23ffffffff6af27",
  "fffffffcf004f48f04fffffff7a266ff9f04ff8004fd988dff888cfff175fd8004fffffff48006f400f6f4",
  "06ffff00f4f40ff4f40ff6fffffffc00f4f48ff5f400f4f72ff7ff0ff4f400f5fc10f5ff88fcfffffffc20",
  "f5f52ffff580f4f6f226f4f44dfff226g19/df88cf4ff54f4f004f7f276fffff4f4f004fcf88dfff88cfff",
  "244fcf88cfff406fcfa8cf600f4fe8cfdff11f5f60ff4ff0ff6fffffffe0ff6f68ff4fff8fcf722f6ff0ff",
  "4f711f5fe10f5ff88ffff40f4fe20f4f735f7f680f4f4110ff4050fff010ef40ffef41f0eg13/6af3ef40f",
  "0ef7236eff0f0ef4210efc554fff898efff15ffc031ffffffff4810efd8f8cffffffff0f04f51fa4f50f06",
  "fffffffd0ff5f58ff4f52f05ffffffff8f8cf73f26fd1f05ffcfccff4f44fd0f04f52f0ff7af26"]

/-- Packed bitset 64 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask64 : Nat := sunMask% [
  "fffef5fef6fffff7f5fffffffeg25/6fdg39/6fffff6f7fff7fffff6ffff66fffff7ffffdfffffcg17/eff",
  "fff66ffff66g10/effffff7g28/c6g111/7fffff7fffffffffdff7g28/5fffff7g15/dfdfff5ffffffff5f",
  "f7fffff5f7fff7fffff7fef7f6ffe6g15/ceffeg20/7ffdff66g10/effefffefdffeg14/5fff6f6fff7f5g",
  "15/7f5fffff5ffcffeg17/cff47fcg21/7f7ffefffff57f5fffffeff67ffffc7fffef6fff6f6fffff7f7ff",
  "fffffeeffeg19/777ffffeeg15/ef6f7g13/efffff766f6fffffffff6f5f67ffffff7f5fcdffffdg17/eff",
  "fffcdefdf7f7g15/ef6f5ffffffff5ff5fefffff776f7fffff7g109/4f6fff666fffff7f7f6fff7g19/ccf",
  "fff7e6g16/cffffdf7f7ffefffff46f7fffffff766fffff7f7fffffdffeefffffffdg26/effcffeeg19/cf",
  "ffffdg20/eefefffffffff7fff6e6fffffffff6fffffdcg16/cfffff44efff7f6g28/57fffff7g19/dg14/",
  "4ff5g20/cffcffdefeg14/cffcfff6f7ffffffff46f5fffef4ff77ffffcef4f7fff5g17/dfffffeg19/6ff",
  "fcfffeg13/cfeg17/efff6f7fff6fffff4fff7f7f7f7fffff7f7f7fff7feeffeg23/eg14/effffef7f7fff",
  "ffffff7f7ffffffffe7f6ffe7f6fefeffff77fffffffffe6fffffdg16/ccg11/6g16/dffffffeffffffeff",
  "fef7ffff66ffffd6g27/dg17/dfffdfdfffdg17/dg17/dg21/efff76efffffffffdg23/ddg11/eeg10/cg1",
  "1/efffffcefffffffff7fffffffeg225/7f6fffff7g33/5f6fff7g17/dfeg11/efffffefffff6fffffeg11",
  "3/7fffff7g19/eg17/efffffeg17/efff7g11/7g17/7fefdfffcg11/5fffff4fdfffeg17/cf7fffdg23/5g",
  "19/7g10/"]

/-- Packed bitset 65 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask65 : Nat := sunMask% [
  "fffff7g105/7g22/dg30/7g17/7g29/6g111/7fffff7g81/7fffff7f7fffffffff7fefff6g125/5ffdffeg",
  "17/cg29/7g11/5fffffeg19/7g49/eg15/efef7g13/efffff7feg11/7f7f7g11/dfffffdg31/7g17/7f7ff",
  "ffffffdff5g17/7g109/efffff7g11/7fff7g44/dg17/dff7g17/7g47/cg23/cg27/eg34/dg30/eg28/d7f",
  "ffff7g61/dg23/dg14/dff5g17/7fffff7g17/dfffffeg27/eg13/cfeg17/efff6f7fffffffff6fff7f7g1",
  "9/efffeg43/ef7f7g11/7fffffffff7fffff7f6g19/effffffdg16/cdg28/dg13/eg11/6fffffeg27/dg45",
  "/dg17/dg25/7g11/dg23/ddg286/7g65/dfeg17/efffff6fffffeg113/7g25/eg17/eg27/7g11/7g19/eff",
  "fffeg19/dfffeg47/5g19/7g10/"]

/-- Packed bitset 66 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask66 : Nat := sunMask% [
  "fffff5fefffffffff5fffffffeg139/eg46/deg111/7fffff7fffffffffdg59/5g11/7fffffff7g11/efff",
  "6g19/efffeg77/dg17/5fffff5ffdffeg17/eg29/7g11/5fffffefff7ffffdffffefffff7fffffffff7g55",
  "/efef7g13/eg19/7f7fffffffff7f5g57/7f5g11/5fffffffff7g229/dg11/dg29/eg51/eg27/effffffdg",
  "16/cg177/5g17/dfffffeg43/eg17/efff6g15/7f7fffffffff7f7fffffffefffeg45/7f7g21/7fffffffe",
  "g26/dg16/cdg28/dg17/ef7fffff6g33/dg63/dg25/7g11/dg23/ddg52/7g233/7fffffff7g59/eg17/eff",
  "fff6fffffeg113/7g25/eg17/eg39/7g19/efdfffcg11/dfffff5fdfffeg47/5g19/7g10/"]

/-- Packed bitset 67 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask67 : Nat := sunMask% [
  "fffff7fff7fffff7g35/7g41/7fffff7f7fffffffff6fffff6fffff7ffffdg36/7g207/7fffff7g39/7f7f",
  "ff7g11/6g19/efffeg23/dg21/efdg21/efeg23/7fffff5ffdffeg17/effdffdg23/7g11/dfffffeg15/ef",
  "ffffeg63/efef7g13/efffffffff7fffffffff6f7g11/dfcdffffdg23/ddffdg19/ef6f7ffffffffdffdff",
  "fffffff6f7g117/6fffff6fffff7f7fffff7g19/cdg23/dg17/d6fffffffff7f6g25/dg29/eg23/dg27/ef",
  "eg32/dg194/7g17/dfffffeg19/7fffdg17/dfeg17/efff6f7fff7fffffffff7f7g11/7fffffffefffeg43",
  "/ef7f7fffffffff7g13/6fffffffffefffff7fffffffffeffffffdg16/cdg28/dg25/6g33/dg17/dfffffd",
  "fffdg17/dg39/efffffefffffffffdg23/ddg41/deg245/6fffff7g33/5fffff7g37/efffff6g119/7g25/",
  "eg17/eg27/7g11/7g25/eg11/dfffff6fdfffeg23/dg23/5g30/"]

/-- Packed bitset 68 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask68 : Nat := sunMask% [
  "fffff7fffefffffff7fffffffeg67/eg22/7g17/dg190/7g15/dff7g34/7g21/dg17/7fffff7fffffffeff",
  "feg19/efffeg47/dg17/5fffffeg23/7fffff5ffdg20/eg29/7g17/eg13/efffffffefffffff7g55/efef7",
  "g13/eg19/7f7fffffffff7f5g39/7g17/6f5g23/7g231/efffffffdg29/eg29/dg23/eg49/eg173/7fff7g",
  "17/dfffffeg43/eg17/efff6g15/7f7fffffffff7f7fffffffefffeg45/7f7g23/efffffffefffffff7g16",
  "/dg16/cdg11/7g34/ef7g39/dg90/7efffffffffdg23/ddg288/7fffff7g39/7g163/7g25/eg17/eg65/eg",
  "11/dfffffffdfffeg17/eg29/dg30/"]

/-- Packed bitset 69 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask69 : Nat := sunMask% [
  "fffffdfffeffff5ff7fc7ff5feg11/cdeg22/5ffdg11/7ffdefdfffffffffefffffffffddffff5ffffff7f",
  "ffffdffffdffffffdg10/dg19/eg22/dg22/ddeg10/76ffff77fffeg17/e76g22/7g10/ef7fffffeg11/7f",
  "ff7fffffefefff7g12/dffcff7g17/5eg15/77eg19/5fffffdg13/7fff7fefefefefff6g19/cfffeffffff",
  "feg57/5fffff6fdfffcg14/5ff4fffff5ffdffeffffffff5ffffffffeg17/cg11/7ffdg14/efffff6fffff",
  "cfefffff7feg29/eg33/efef7g13/efff6g15/7f5fffffffff7f5fffffdg15/7g25/dfffffffff7f5ffdg1",
  "4/dfff7f7ffdffdg223/efefffffffcg19/efefffcfffefffffffffefffffffdfffffffcfffdg21/efefcf",
  "eg21/cffffffdg16/cg177/5g17/dfffffeffffffffdg23/7g10/eg17/efff6g15/7f5g13/cfff4fefffef",
  "ffffffdd7fffffffefffffff7fffffffffefffffffff7f7ffdffdg13/7f7fefffffffeffffff77ffffdfff",
  "ff7ffffcdg10/c56fffcdg17/dg10/dffffffdg10/ef7fffff6g33/dg11/dg39/dfffffdg25/5fffff67ef",
  "fff7ffffcg17/e7ffffddg10/7feffff5g10/dfeg23/effffdeg113/7f7ff77ffff57fefffff5fffffefff",
  "fffff76ffffdg11/7fffff5ffcfffffffff6ffffdeg11/7g10/defcfff7f6fffffffff7feg19/dfeg17/eg",
  "15/efefdfffefdfff7fffefefefff6fffcfefcfefffefefefffffffffeg17/efffffffffefffffff77ffff",
  "f7ffeg25/efefff7f7f7fefffff6f7fffefffffffffefcfffffcfffeg13/efffefffffff7fffffffffeg37",
  "/cfffffdfffcg11/cfffff5fdfffeg17/eg17/dg11/5g17/6f7g10/"]

/-- Packed bitset 70 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask70 : Nat := sunMask% [
  "fffffdfffeg15/eg13/eg37/7fffffdfffffffffefffffffffdg61/eg22/dg23/deg111/7g15/dg20/dg38",
  "/7fffffdg13/7fff7fffffffeg23/cg77/dg21/dffffffffdffeg17/eg29/7ffdg14/efffff6fffffffeff",
  "fff7feg63/efef7g13/eg19/7f5g11/dg21/7g35/7f5ffdg18/7f7ffdg236/dg25/dg29/dfffdg49/cffff",
  "ffdg16/cg177/5g23/eg43/eg17/efff6g15/7f5g13/cfff4fefffeffffffffd7fffffffeg27/7f7ffdffd",
  "g15/7feg15/7g16/dg16/cdg28/dffffffdg10/ef7fffff6g33/dg51/dfffffdg31/7fefffffffffdg23/d",
  "dg12/eg46/deg133/dg15/eg35/effffdg66/eg17/eg19/dfffffdfffffffffefefff6fffffffffefffeff",
  "fefffffffffeg71/efefff7f7f7fefffffef7fffeg11/cg23/efffeg55/cfffffdfffcg11/dfffffdfdfff",
  "eg47/dg19/7g10/"]

/-- Packed bitset 71 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask71 : Nat := sunMask% [
  "fffffffffefffffffffcfff5feg13/eg22/dg20/dfffffffffeg71/eg47/eg111/7g15/dg21/eg37/7g19/",
  "7fffffefefeg25/eg108/dg20/eg29/7g23/efffffeg73/efff7g13/efff7g17/7g71/7g323/dg73/dg177",
  "/5g23/eg43/eg17/efff7g31/cfff4fefffeg17/eg29/7fffffdg17/eg31/cdg12/efffcdg17/dg10/dg17",
  "/eg41/dg51/dfffffdg33/efffffffffcg23/ddg17/dg12/eg145/7g17/7fffffefffffffffeg35/eg71/e",
  "g17/eg19/dfffffdg25/efffffffeg81/efefff7fffffefffffeg17/cg23/efffeg55/efffffdfffcg19/d",
  "fffeg47/dg19/7g10/"]

/-- Packed bitset 72 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask72 : Nat := sunMask% [
  "fffffffffefffffff7fefffdfeg11/dfeg37/7g15/eg22/7g17/dg206/dff7g17/7g16/7g21/5g23/7ffff",
  "fffefffeg19/efffeg65/5fffffeg29/5ffdg11/5ffffffffeg29/7g17/efffff6fffffffeg71/efff7g13",
  "/eg19/7fdfffffffff7f5g21/7g35/7f5g23/7g231/efffffffdg21/efffffffefffffffffeg19/dg23/eg",
  "49/cg177/5g17/dfffffeg43/eg17/efff6g31/efffefefffeg71/efffffffefffffff7g16/dg10/d5ffff",
  "cdg46/ef7g39/dg11/dg78/7efffffffffcg18/7ffffddg28/dg181/eg35/eg47/7g21/dg71/efffffffef",
  "ffffffffeg27/efffffff77g34/efefffffff7fffffffef7g15/cfffffcfffeg13/efffeg61/dfffcg11/d",
  "fffffffdfffeg17/eg29/dg30/"]

/-- Packed bitset 73 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask73 : Nat := sunMask% [
  "fffffffffefffffffffcfffffeg11/dfeg41/eg34/7g107/7efffffffffeg42/7g10/efffffffeg81/7g18",
  "6/dg11/5g70/eg71/eg17/eg383/dg29/dg77/dg245/eg17/eg35/cfffffeg90/7g17/dg10/d5efffcdg17",
  "/dg28/eg132/7g10/cg18/7ffffddg10/7ffffff7g192/eg35/efffffeg63/dg71/efffffffefffffffffe",
  "g35/77g34/eg17/eg17/efffffeg17/eg11/7g53/dg106/"]

/-- Packed bitset 74 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask74 : Nat := sunMask% [
  "fff6f7fff67ffff5fffffff5g13/cffdfffff67fff5g15/dfddg10/efffffffffcf44fffffc7fffffffffe",
  "fffffefffffdffffdg19/dfffdfcg22/ddg46/6fffff7f7fffffffeffeeg10/e6g15/7g17/7fffffefffff",
  "6fffff6efffffe7ffffffff7ff6fffffffffdfdff5ffffffffeffffffffdff4g26/ddfdfffffdffffffff5",
  "dfffffdf4fffff7g10/6effff7g14/effeefffffffeffeefffffffffdfdg13/dfdddfffccdg22/ceg29/5f",
  "fdffefffffffdfff4f5fff6ff5ffdg23/7ffffffff7ffffffffeg15/efffff77ffffff7g22/eeffffffff7",
  "7ffffffeg16/667g13/eff6eff7ff7ffffffff76f7ff7ffffffdfdfddfffffffcffffffffcffc5feff6fff",
  "ddfdfff77g16/645fffeefff7e7ffcffedff7fe7g117/6feff76fffff7f7fffff4g13/e7ffffedffeffd5f",
  "dg14/ddfffffff5fffeffff57g10/7ffeffffffff7ef6ff7f7ffff5fdff7fffffffceffffffff7fe7ffff4",
  "6fff5fdff777g11/ddfff545g22/deg11/eg22/eeg13/effeeg10/eg32/dg127/6f7fffffffff5fffffffd",
  "g13/effd4ffffdg24/dg19/ef6f6g15/766fff7fffffff7fffffefefffeg11/7ffffeg28/767fffffffff7",
  "g12/e6fffffffffeg11/dg10/dg10/cfffffcdg10/77g10/dfdg21/cf5ffff7g24/dg21/dfffdfdfffffff",
  "dfdg17/dg19/dfffdffffdfffffffff7e6fff7e7ffffffffdg17/e7ffff5df5g20/dfddffffddfffffefff",
  "5efffdfd5fffffdg232/7fffff7f7g22/ddfffffffff7fdg16/dfffffdg11/dffffffdfffff7g117/76g18",
  "/effffceg16/7eg10/6g16/5dg10/55fffff5g17/eeg11/dff5ff6ffdfcefffffffd5ff5ffdffffffffdg2",
  "2/cdffffffff5fffffffcfff7fcfffffff"]

/-- Packed bitset 75 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask75 : Nat := sunMask% [
  "fff6f7fff6fffff7g30/7ffff7g29/efffffffffdf7fffffff7fffffffffefffffeg10/dg215/7g65/7g25",
  "/7effff7g14/eg27/dg17/dffffddg23/eg29/5g19/dffffff7ffdg23/7ffffffff7ffffffffeg15/effff",
  "ff7ffffff7g32/7g24/e77g13/efffeff7ff7fffffffff7f7ff7ffffffffdg10/dg24/dg21/7f7fffeffff",
  "7e7fffffffff7ff7g117/6fefffffffff7f7fffff7g19/edfffffdg17/dg17/57g10/7ffefffffffffefeg",
  "11/dg28/dg24/dffffdg24/eg49/eg47/dg127/7f7fffffffff7fffffffdg22/dg24/dg19/ef6f6g15/776",
  "fff7fffffff7fffffffeg49/777fffffffff7g13/efffffffffeg22/dg16/cdg22/dg23/effffff7g52/df",
  "ffffffffdg17/dg39/e7fff7e7g32/5df5g20/dg18/5efffdg451/77g23/dg17/7g11/7g16/7dg10/75g24",
  "/eg11/dg35/dg23/dg30/"]

/-- Packed bitset 76 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask76 : Nat := sunMask% [
  "fffffffff67ffff7fffffffdg22/7g34/efffffffffdf7fffffff7g239/dff7ffffffffeg71/7g16/7g14/",
  "efffeg23/dg22/dg24/eg29/5ffdg20/eff5g44/eg21/77ffffff7g32/7g24/67g18/eg29/dg10/dg17/7f",
  "ffdffdfff7g17/67g11/7g12/7g131/7g25/edg80/dg28/defffffdg22/dg24/eg49/eg195/dg67/efff6g",
  "21/7fffffff7fffffffefffeg45/77g24/eg32/dg16/cdg11/7g34/ef7g57/dfffffffffdg62/7e7ffffff",
  "ffdg23/5df5g44/dffdg244/7g60/dg11/dg155/deg16/7eg10/7g29/5g36/dg11/eg23/dg54/"]

/-- Packed bitset 77 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask77 : Nat := sunMask% [
  "fffffffff6fffff7g30/6ffff7g41/77g28/dffffdg19/dg28/dg166/7g65/7g46/effeffffffffeffeeff",
  "fffffffdfdg15/dfdffffcg23/ceg29/5g13/dfffefdffffff7g35/7ffffffffeg22/7ffffff7g22/eefff",
  "fffff7fffffffeg17/7g17/6g21/7ffffffdfdg10/cffffffffeffcdfffffffffdfdg21/77ffffeefff7e7",
  "fffffedff7feg130/7f7g25/edfffffdffdg14/ddg16/57g10/7ffeg16/7ffffdfdg10/cg11/eg10/5g19/",
  "dffff4g23/deg34/eg14/eg14/eg32/dg147/dg47/dg19/ef7f6g21/7fffffff7fffffffeg50/eg10/7g12",
  "/eeg21/dg10/dg10/cfffffcdg10/7g11/dfdg21/cfdffff7g46/dfffdfdfffffffdfdg17/dg28/dg17/7g",
  "26/efffff5ff5g20/dfdg12/effffffffdfd7g473/cg29/7g16/5dg10/d5fffff7g33/7fffffdfcfffffff",
  "ffdg37/cg17/efff7fcfffffff"]

/-- Packed bitset 78 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask78 : Nat := sunMask% [
  "fffffffff6fffff7g30/7ffff7g29/efffffffffef77ffffff7g26/dg19/dg76/efffff7f7g57/7g11/6ff",
  "fff7g31/dff5g74/cfffff7g31/efffefffffffeg15/dg22/dg24/eg29/5ffdg23/5g44/eg21/7fffffff7",
  "g33/7g23/7g40/7ffffffffdg10/dg11/dfffffffffdffdg21/77ffffefffffe7ffffffdg128/7ffffffff",
  "7fffffdg19/edg56/eg23/dg10/deffffffff7g12/7fdg22/dg23/deg49/eg195/dg67/ef7f6g35/efefff",
  "eg71/eg32/dg10/cfffffcdg46/eg53/dfffffdfffffffffdg37/dfffdffffdg15/7g10/dg18/7ffff5df5",
  "g44/dffdg244/7g24/dg10/7g36/dg12/7g137/effffdeg16/7g11/7g29/5g36/dff5fffffdffeffffffff",
  "5fffffdffffffffdg54/"]

/-- Packed bitset 79 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask79 : Nat := sunMask% [
  "fffffffffeefffff7ffefff7feg11/cfeffffff6g18/dfffffffdff7ffffeeffffffffdff6fffff67g14/d",
  "fcdg11/dg14/dedfffffeg53/cg15/7eefff7ffffefffffeffeffffffffe7eeg21/7feffffffffeffeffff",
  "eeg17/eg21/5ff5ff7ffffefffeg13/6fffefffffff7fff6g23/efffffffefffefffff7g128/7ffffffff5",
  "ffdfcfffffffff5fcfffffceg16/d4g10/eg11/dffffffeg22/efffff7ffffff6g13/eg35/eff6g17/67g2",
  "2/efffff75fffffdffffcg11/cfffff6g10/e6fffff47fffffffffe4fffffefffff5ffffffdffff47g231/",
  "efdfffffdfffffffeffcefffffffe7eeff6ff4efffffff77e66fffff5fffffffeff4g23/deg49/cg195/dg",
  "38/7fd5g10/dg14/efff6g22/ddfffffdfcfffcfefffefffffffdffffffffcefffffffffefeffffecfffff",
  "ffffeeffffeeg17/eeg14/dfffffdffffeffffffdg10/c5efffcdg11/7fffff5g28/eg30/dg11/dg10/ddg",
  "52/dfffdffffdg15/5feffffffffcg18/7feff5df4g15/7feg17/effffffffdffdfffff5g16/eefffff7ff",
  "ffffffeffeg10/eeffffffeg11/efffffeg10/effffefeffff7g143/7g23/dff7g21/7g22/5fffffdfffff",
  "d7g15/efffffff7fe7ff6g13/efffffefffefffffff77ef7fffff6g25/efff6g31/cfffefeffceg13/6ff7",
  "efffffff7ff6fffff4eg22/5ffcg30/dffdfd7fffffdffeffffffff5ffffffffeg14/dffdg29/eg12/"]

/-- Packed bitset 80 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask80 : Nat := sunMask% [
  "fffffffffefffffffffefffffeg11/cfeg25/dg15/eg18/77g46/dg75/7efffffffffeg17/e7eg22/7g10/",
  "efffffffeg43/dff7ffffefffeg25/7g45/7g137/5ffdfdfffffffff5fdffffffeg16/dg30/eg85/eff7g1",
  "8/7g29/5g10/dg11/dg16/effffff5g10/e7g11/7g11/77g231/efffffffdg20/7efffffffeffffffff7ef",
  "ffffffdg10/5g24/eg49/eg195/dg38/7fddg10/dg14/efff6g31/efffefefffeg35/eg35/eg32/dg10/quadGeo2R04PosZ_c5",
  "efffcdg11/7fffffdg28/eg53/dg78/7g10/cg18/7ffff5dg17/7g31/dg269/dg47/dg146/cfffffeffdeg",
  "13/6fffefffffff7ff7fffff5eg22/5ffeg33/dff7fffffdffeffffffff5ffffffffeg14/dffdg42/"]

/-- Packed bitset 81 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask81 : Nat := sunMask% [
  "fffffffffeffffff7ffefffffeg11/dfeg33/dff7g23/7g123/7effff7ffffeg42/7g10/efffffffeg40/5",
  "fffff7g22/6g11/7g186/dfdfffffffff5fdg23/dg59/7g56/eff7g47/7g11/dg11/dg16/effffffdg10/e",
  "5g23/7g232/eg28/7efff6g11/77g16/eff7g74/cg234/7g13/dg14/eg35/cfffffeg11/dg84/dg11/dg10",
  "/d5efffcdg17/5g28/eg53/dg78/7g10/cg18/7ffff5dg17/7g31/dg29/7ffffffffeg13/eg41/effffff7",
  "g143/7g23/dg76/efffffffffeg35/77g34/eg35/efffffeffdg14/6g11/7ff7fffffdg23/5ffeg30/dfff",
  "ff7fffffdg11/5g23/dg45/"]

/-- Packed bitset 82 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask82 : Nat := sunMask% [
  "fffffffffeffffff7ffffffffeg11/effffffff7g34/eg37/dg105/effff7g47/7g10/eg48/dfffff7g62/",
  "eg11/eg143/5g23/eg47/eg49/eg57/7g40/dg11/dg16/e7g16/e5g11/7ffffffdg256/deffffffff7ffff",
  "fff5g10/eg18/dg74/eg195/dg38/7fd5g25/efff6g35/efefffeg35/eg68/dg10/c5ffffcdg11/7fffffd",
  "g28/eg53/dg53/dfffdg20/5g10/dg18/7ffff5df5g15/7g28/dffdg29/7ffffffffeg21/eg17/eg17/eff",
  "ff7g143/7g23/dg24/7g22/dg150/efeffdeg13/6ff7efffffff7ff7fffffdeg22/5ffeg36/7fffffdffef",
  "fffffff5ffffffffeg14/dffdg42/"]

/-- Packed bitset 83 in the quad geo2r04pos z certificate. -/
noncomputable def certificateQuadGeo2R04PosZMask83 : Nat := sunMask% [
  "fffffffffeffffff7ffffffffeg20/7g183/7g47/7g59/5fffff7g223/cg11/cfffffcg17/dg11/eg41/ef",
  "ffff7g59/7g17/eg29/7g11/cg11/cfffffeg10/e6fffffcg10/e4fffffefffff7g273/7fefffff5ffffff",
  "fff7f6g17/cg74/eg234/7g13/dg14/eg41/eg20/eg17/eg11/eg39/dfffffdg11/dg10/d5ffffcdg17/dg",
  "28/eg30/dg11/dg10/ddg77/5g10/dg18/7ffff5df4g15/7feg17/eg11/dg23/efffff7ffffffffeg14/eg",
  "47/7g143/7g23/dg47/5g74/77eg33/eg41/effcg14/6ff7ffffffff7ff6fffffcg23/5ffeg35/d7fffffd",
  "g11/5g23/dg45/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R04PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R04PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R04PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R04PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R04PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R04PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R04PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R04PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R04PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R04PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R04PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R04PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R04PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R04PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R04PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R04PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R04PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R04PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R04PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R04PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R04PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R04PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R04PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R04PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R04PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R04PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R04PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R04PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R04PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R04PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R04PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R04PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R04PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R04PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R04PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R04PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R04PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R04PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R04PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R04PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R04PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R04PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R04PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R04PosZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R04PosZMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R04PosZMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R04PosZMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R04PosZMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R04PosZMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R04PosZMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R04PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R04PosZMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R04PosZMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R04PosZMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R04PosZMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R04PosZMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R04PosZMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R04PosZMask57
private noncomputable def m57 : Nat := (sunMask% ["g2592/"])
private noncomputable def m58 : Nat := (sunMask% ["g2592/"])
private noncomputable def m59 : Nat := certificateQuadGeo2R04PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo2R04PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo2R04PosZMask60
private noncomputable def m62 : Nat := (sunMask% ["g2592/"])
private noncomputable def m63 : Nat := certificateQuadGeo2R04PosZMask61
private noncomputable def m64 : Nat := certificateQuadGeo2R04PosZMask62
private noncomputable def m64c0 : Nat := certificateQuadGeo2R04PosZMask63
private noncomputable def m65 : Nat := certificateQuadGeo2R04PosZMask64
private noncomputable def m66 : Nat := certificateQuadGeo2R04PosZMask65
private noncomputable def m67 : Nat := certificateQuadGeo2R04PosZMask66
private noncomputable def m68 : Nat := certificateQuadGeo2R04PosZMask67
private noncomputable def m69 : Nat := certificateQuadGeo2R04PosZMask68
private noncomputable def m70 : Nat := certificateQuadGeo2R04PosZMask69
private noncomputable def m71 : Nat := certificateQuadGeo2R04PosZMask70
private noncomputable def m72 : Nat := certificateQuadGeo2R04PosZMask71
private noncomputable def m73 : Nat := certificateQuadGeo2R04PosZMask72
private noncomputable def m74 : Nat := certificateQuadGeo2R04PosZMask73
private noncomputable def m75 : Nat := certificateQuadGeo2R04PosZMask74
private noncomputable def m76 : Nat := certificateQuadGeo2R04PosZMask75
private noncomputable def m77 : Nat := certificateQuadGeo2R04PosZMask76
private noncomputable def m78 : Nat := certificateQuadGeo2R04PosZMask77
private noncomputable def m79 : Nat := certificateQuadGeo2R04PosZMask78
private noncomputable def m80 : Nat := certificateQuadGeo2R04PosZMask79
private noncomputable def m81 : Nat := certificateQuadGeo2R04PosZMask80
private noncomputable def m82 : Nat := certificateQuadGeo2R04PosZMask81
private noncomputable def m83 : Nat := certificateQuadGeo2R04PosZMask82
private noncomputable def m84 : Nat := certificateQuadGeo2R04PosZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [70282, 22236, 24996, 22219, 60, 39787, 39825, 68975, 167131, 33567, 44180, 95809, 59311, 28449,
    17115, 78308, 76894, 76853, 188724, 172727, 40422, 17017, 155311, 16933, 221313, 6974, 16946,
    43424, 59278, 17083, 64055, 34005, 63815, 40984, 127334, 76906, 95951, 239197, 173957, 71011,
    44532, 118699, 127426, 50518, 398, 184434, 39999, 7690, 29492, 31976, 50816, 40259, 184646,
    91848, 64033, 245567, 118277, 45267, 51114, 45049, 65848, 136259, 18190, 18350, 76922, 127152,
    18094, 126824, 155119, 129409, 7782, 31997, 72913, 22857, 25941, 97867, 25351, 101623, 167324,
    120775, 18377, 60272, 229782, 17850, 117572, 124938, 51404, 45203, 120819, 179126, 798, 31523,
    97517, 97882, 40324, 25443, 51301, 18141, 216244, 80822, 60205, 72474, 60087, 42382, 79579,
    182355, 190012, 23402, 38592, 1040, 69009, 78894, 61312, 18976, 127740, 51507, 179973, 168018,
    218364, 198072, 157436, 65402, 121830, 156781, 121870, 61461, 163373, 217315, 77233, 102292,
    61519, 170356, 179454, 32227, 28616, 125434, 151975, 134644, 45617, 77204, 213207, 45335,
    51539, 19091, 189926, 2165, 121258, 162945, 150036, 121344, 137574, 40685, 198325, 32249,
    40628, 25958, 81699, 79913, 34707, 24377, 9267, 170368, 170729, 184510, 69511, 140489, 159818,
    82348, 211294, 108993, 54472, 90988, 53939, 182290, 96352, 10392, 90102, 106445, 127690,
    54159, 121611, 32711, 26938, 121678, 80068, 127196, 39325, 155486, 80929, 26135, 175138,
    47377, 46163, 218619, 206868, 221365, 98788, 35431, 73858, 112508, 61758, 115720, 121955,
    121971, 66978, 40585, 31016, 35521, 157336, 197989, 73998, 46301, 3411, 42733, 53021, 200128,
    208831, 39115, 71595, 61917, 106785, 86596, 250775, 93023, 88235, 87478, 118348, 85763, 64594,
    10755, 53441, 211325, 82610, 211336, 165102, 90741, 73400, 81198, 10938, 167963, 146537,
    90940, 198888, 172938, 211260, 52613, 149376, 185370, 228028, 101151, 80044, 66906, 80980,
    53733, 3383, 92918, 134793, 195181, 69348, 142201, 35565, 82038, 71325, 221413, 182464, 24772,
    74078, 10665, 212937, 10788, 164896, 237063, 20473, 20484, 9602, 31595, 180643, 91042, 229838,
    261215, 130399, 257673, 193098, 12341, 103339, 242396, 261223, 256789, 54902, 65617, 138719,
    155517, 12465, 116170, 260197, 149487, 200276, 125911, 151352, 125923, 12642, 255481, 42784,
    160543, 88543, 83002, 142649, 165327, 261240, 185678, 244556, 246267, 209999, 209944, 4719,
    215011, 160671, 36328, 128074, 247833, 242943, 217621, 252470, 12920, 122602, 65634, 219506,
    86905, 77657, 165509, 143016, 190781, 83342, 55579, 254980, 116395, 122830, 68249, 190841,
    261258, 168511, 71995, 175628, 231448, 108285, 188084, 159266, 5196, 228931, 135254, 110569,
    64767, 62632, 157898, 181529, 222941, 239359, 5312, 215927, 5331, 177493, 114042, 42982,
    227767, 237836, 143805, 14137, 235369, 163554, 257715, 158833, 123038, 206128, 261275, 139279,
    204701, 116906, 176038, 227144, 251543, 250593, 123245, 14405, 177557, 123349, 153369, 117022,
    171735, 180409, 216795, 128244, 120266, 224861, 189449, 241741, 133214, 219028, 89021, 255259,
    105180, 33922, 196532, 166577, 233179, 186856, 49663, 49669, 186867, 172292, 226138, 174228,
    239642, 106322, 16025, 105361, 58088, 246924, 236320, 49963, 161931, 89223, 148978, 16399,
    238217, 89323, 239789, 162011, 76494, 105607, 250022, 151785, 251716, 89444, 248103, 85578,
    30805, 162179, 167666, 63724, 85818, 226285, 95760, 175549, 226292]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [16810, 39, 23966, 16859, 50285, 16819, 44115, 22383, 114165, 31762, 167159, 68327, 17131,
    167200, 97476, 178302, 188241, 39897, 173674, 7105, 59494, 135875, 150453, 44271, 135889, 513,
    22442, 182934, 167150, 42036, 7395, 70929, 29442, 50918, 19575, 91616, 22421, 175267, 100387,
    23223, 84389, 50474, 70343, 124977, 108589, 137773, 7872, 78908, 167264, 84435, 78727, 108805,
    31341, 90711, 59684, 33692, 125056, 73008, 188292, 120788, 22952, 1258, 180205, 91732, 155681,
    29593, 78825, 1481, 80784, 2032, 2059, 138147, 65944, 1156, 172815, 31505, 71054, 17575, 7982,
    64118, 120755, 42405, 168817, 203941, 117787, 29940, 227338, 136602, 128902, 52526, 23470,
    216897, 47595, 90021, 47156, 43726, 108117, 46367, 69257, 51099, 200869, 60258, 60295, 60332,
    136334, 86504, 197553, 229708, 31684, 2742, 141877, 70878, 151996, 88057, 99546, 219206,
    201156, 61600, 167970, 82164, 192403, 192563, 164720, 61645, 149394, 32292, 92776, 147949,
    179521, 214598, 3804, 33848, 175311, 114333, 127491, 167390, 230397, 121993, 26233, 130318,
    217106, 92896, 43969, 11389, 135934, 29880, 197780, 61845, 225455, 42745, 3962, 35092, 91016,
    200210, 118840, 142038, 88267, 3615, 44050, 122368, 53437, 11769, 126984, 112591, 134929,
    12237, 77501, 258331, 12323, 169596, 67218, 257691, 251170, 142806, 177353, 222840, 194371,
    152770, 160230, 165678, 56037, 259698, 69920, 217151, 158775, 175164, 208950, 110957, 149801,
    37891, 148951, 124609, 112288, 67944]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [50487, 68778, 84, 98, 98115, 127129, 383, 196870, 24036, 193202, 107653, 59406, 50309, 207246,
    149825, 147490, 7375, 40500, 44355, 22611, 22843, 168425, 167745, 187926, 17966, 86183,
    164199, 98153, 174279, 60254, 121719, 40006, 61365, 182233, 73746, 91946, 68353, 100979,
    71176, 125257, 113900, 80921, 69280, 129942, 10976, 109123, 20350, 39161, 74137, 229841, 4920,
    128129, 195861, 193915, 5409, 85363, 218997]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22285, 245, 98, 135854, 106541, 24042, 78607, 196870, 225229, 22739, 59406, 7375, 383, 107653,
    112954, 115151, 50452, 68817, 22610, 22843, 59659, 167745, 80754, 187926, 69601, 40500, 44355,
    45130, 115175, 72851, 17674, 189792, 60254, 121719, 40006, 125174, 182233, 164300, 73746,
    100979, 125257, 80921, 92649, 109123, 20350, 74137, 229841, 128129, 110506, 165763, 15657,
    242233]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R04.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo2R04PosZ_c5` for the quad geo2r04pos z case. -/
noncomputable def quadGeo2R04PosZ_c5 : List Nat :=
  [50487, 68778, 84, 44377, 98, 127129, 98115, 196870, 24036, 193202, 107653, 91767, 86141, 42003,
    44355, 7375, 68407, 168425, 22308, 169966, 68817, 17966, 95888, 34536, 44759, 64366, 71176,
    125257, 66948, 172990, 44014, 20350, 9551, 195426, 74137, 47236, 88607, 252550, 215043, 4920,
    128143, 195861, 189280, 193915, 147104, 5409, 233497, 135358, 15657, 154255, 85363, 200551,
    238205, 141181]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) quadGeo2R04PosZ_c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22285, 84, 44377, 127129, 98115, 42003, 24036, 193202, 225229, 147490, 7375, 44355, 188777,
    59599, 22610, 22843, 80754, 187926, 170616, 40500, 50452, 169966, 68817, 95888, 34536, 115175,
    121719, 182233, 164300, 73746, 66317, 92239, 113900, 136313, 125661, 115504, 194599, 172990,
    20350, 195426, 229841, 225748, 88607, 215043, 128129, 195861, 108639, 165763, 147104, 56230,
    233497, 15657]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 23966, 187301, 16819, 16859, 50285, 44115, 114167, 22285, 135854, 97476, 68327, 17131,
    167200, 225229, 22442, 167734, 217298, 124868, 59494, 24042, 40500, 28441, 78607, 178302,
    59248, 50452, 22739, 42036, 198061, 167150, 135889, 141695, 77930, 68817, 72851, 29442,
    175267, 70943, 513, 42003, 7395, 203941, 108807, 19574, 22843, 220832, 34433, 44687, 383,
    51099, 31341, 200869, 1258, 188777, 108589, 7927, 173949, 115151, 34512, 91616, 167264,
    136746, 29593, 73746, 2032, 101948, 31505, 71054, 2672, 34536, 7678, 33692, 125160, 72967,
    24171, 167753, 80754, 60148, 73064, 147522, 247468, 84389, 136602, 100979, 164720, 22610,
    45199, 149935, 44976, 151818, 59760, 115301, 182233, 183758, 45648, 2059, 151996, 187926,
    192403, 187445, 92776, 11275, 200973, 47595, 69601, 141994, 145723, 112591, 109542, 50466,
    43441, 96045, 50732, 96410, 115175, 168817, 41345, 34602, 86504, 121719, 1481, 43644, 140415,
    51528, 70878, 216055, 78040, 149866, 225642, 125661, 88057, 101655, 201156, 175944, 192567,
    92649, 147759, 138478, 170678, 2365, 64482, 98320, 142373, 86711, 242773, 216897, 109123,
    3804, 90021, 47156, 169532, 217106, 20286, 105976, 29880, 197780, 61845, 3962, 200210, 176672,
    74137, 53437, 39252, 115668, 46377, 115895, 229841, 245180, 54731, 12323, 67218, 177353,
    128129, 152770, 236432, 237133, 110506, 181477, 165763, 165804, 215307, 93900, 110957, 123290,
    80245, 217897, 144150, 129114, 15657, 251509, 149801, 144990, 148940]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [70668, 245, 39897, 163999, 167159, 188241, 45130, 98, 150453, 135875, 59163, 182934, 140296,
    50918, 84435, 7105, 18027, 112954, 108799, 51061, 120759, 42405, 22952, 59659, 72749, 180205,
    44874, 125174, 129837, 227338, 125257, 38570, 7194, 73142, 90711, 60305, 50886, 60332, 168425,
    189792, 136334, 225667, 19655, 229698, 31684, 87700, 121217, 172869, 102216, 2148, 60481,
    80921, 138147, 61677, 53704, 47447, 113909, 183266, 214598, 33848, 43712, 92896, 20350,
    118840, 142038, 126984, 160230, 103775, 247136, 79265, 228912, 213118, 153012, 184030, 83752,
    85463, 148951, 76439, 210642, 242233]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [16810, 6807, 24001, 70567, 245, 163999, 39897, 50918, 31228, 81354, 22663, 59163, 102075,
    169966, 76995, 45130, 51061, 84435, 59350, 18027, 73142, 59659, 125174, 227338, 125257, 70783,
    98350, 97836, 170053, 38570, 7194, 87665, 90711, 50886, 189789, 189792, 19663, 129837, 18531,
    121225, 172869, 102216, 45521, 192556, 84998, 46287, 20350, 126986, 160610, 195861, 217748,
    228902, 247140, 21024, 154301, 242233]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [16810, 70567, 39897, 188241, 150453, 50918, 135875, 22421, 7872, 84435, 59350, 73008, 169966,
    7105, 60305, 23223, 167159, 120844, 120788, 120759, 180205, 91732, 227338, 157079, 1156,
    42405, 90711, 136334, 225667, 229708, 31684, 121217, 2148, 60481, 136313, 45521, 19274,
    115504, 23470, 194599, 214598, 33848, 121993, 43726, 118840, 126986, 46367, 134929, 77501,
    258331, 225748, 160610, 195861, 160230, 259698, 184030, 154301, 85463, 148951, 76439, 210642]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16810, 50290, 70567, 135863, 17303, 84435, 169966, 59350, 51061, 73016, 7105, 76995, 167854,
    120844, 160022, 180205, 91732, 96106, 129837, 125257, 250996, 119196, 18027, 38570, 60266,
    7194, 7473, 1354, 229698, 1944, 172869, 70783, 136313, 147590, 45521, 80921, 115504, 138147,
    167998, 192556, 84998, 214598, 53982, 122015, 148008, 225748, 160610, 215033, 90453, 251927,
    195861, 247136, 36942, 223175, 162600, 154301, 257659, 148959, 76439]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [16810, 39, 50285, 16819, 44115, 68778, 114167, 84, 184559, 22334, 77906, 150453, 167159,
    163997, 42003, 188241, 193202, 22697, 50349, 86141, 7105, 39897, 135889, 25182, 167150, 44377,
    363, 50474, 127129, 50918, 44271, 172761, 238660, 108805, 120788, 70943, 22421, 120844, 33682,
    182934, 1156, 125056, 17385, 24171, 44759, 169966, 97836, 68817, 95888, 90711, 7855, 41345,
    188777, 78908, 167264, 25638, 157213, 180205, 91732, 31848, 80784, 189717, 31331, 18254,
    64274, 81484, 73008, 124977, 29593, 60173, 29940, 68353, 92239, 79966, 217349, 51099, 60179,
    65944, 200869, 31505, 86179, 1354, 1258, 60295, 84389, 86504, 197553, 250052, 214462, 2742,
    136602, 66317, 60899, 225634, 194599, 61645, 92785, 43726, 125715, 61869, 44014, 108117,
    46367, 42405, 60266, 97548, 60148, 2689, 41384, 9042, 73289, 18973, 193612, 229708, 77160,
    180117, 160387, 91960, 134495, 19063, 113900, 19274, 219206, 115504, 73553, 19984, 232271,
    190296, 32292, 92776, 214598, 47595, 33848, 182325, 114333, 26233, 169532, 109139, 141988,
    172990, 61845, 225455, 256240, 196983, 39148, 157079, 35092, 61945, 200210, 53115, 88267,
    11769, 122398, 148008, 112591, 195452, 4119, 243224, 225748, 242858, 177141, 242048, 88607,
    242910, 257685, 251170, 181271, 142806, 20637, 88762, 195861, 143226, 112883, 260000, 116531,
    260225, 221655, 13895, 56037, 253451, 158765, 254549, 147104, 56230, 222981, 197139, 131529,
    208950, 233497, 123290, 144130, 230001, 49416, 15657, 154255, 85363, 184030, 154301, 200551,
    257659, 206804, 249848, 192028, 240863, 133921, 141181, 230660]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23966, 22383, 6842, 64929, 98115, 167200, 43397, 31762, 91767, 59684, 17947, 22434, 42036,
    17966, 19575, 50555, 513, 84435, 22308, 28441, 44355, 175267, 613, 50691, 100387, 222613,
    188292, 155681, 2059, 34726, 201354, 173674, 172815, 71054, 98153, 1336, 136334, 128902,
    125257, 81532, 121920, 151996, 73375, 201156, 23470, 167970, 61091, 147949, 121993, 217106,
    9551, 47236, 130639, 228874, 251925, 141511, 193915, 196060, 5409, 135358, 239763]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30850, 23966, 22383, 16859, 31762, 7395, 59599, 84435, 22434, 42036, 19575, 59684, 80754,
    28441, 34536, 175267, 100387, 180175, 188292, 73746, 159010, 2059, 90021, 97476, 33635,
    172815, 71054, 115175, 1336, 70343, 45648, 151996, 136313, 125661, 101083, 201156, 23470,
    96516, 167998, 82164, 164720, 147949, 121993, 217106, 29880, 213020, 115977, 251927, 259698,
    69920, 110957, 206782, 124609]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30850, 22383, 6842, 64929, 98115, 31762, 91767, 44434, 19575, 34024, 17947, 33635, 40542,
    50555, 81649, 50691, 84435, 22308, 28441, 173674, 1336, 125152, 613, 72844, 222613, 180175,
    65892, 2059, 174577, 34726, 145674, 201354, 7762, 172815, 71054, 7473, 96210, 188292, 155681,
    121920, 73375, 125661, 167998, 82256, 69341, 226482, 47236, 195690, 251925, 135358]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [30850, 6842, 167734, 64929, 124876, 22285, 189680, 59350, 7678, 60307, 8268, 91767, 17947,
    40542, 51076, 80764, 84435, 201849, 33635, 175267, 125152, 180175, 216267, 159010, 34726,
    64448, 47368, 28441, 7762, 71054, 1205, 1336, 7473, 613, 81405, 155681, 179480, 140415,
    151930, 78040, 73375, 167998, 164720, 82256, 145674, 217106, 107337, 29880, 24445, 187873,
    3596, 213020, 251925, 144990, 239763]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [16810, 50285, 44115, 30850, 16859, 22285, 50290, 97476, 42003, 70567, 101924, 163997, 135863,
    150453, 167734, 135854, 44284, 124876, 38526, 7105, 31461, 59350, 59494, 50474, 28441, 50452,
    87392, 25182, 158896, 40438, 7395, 272, 68817, 19574, 31505, 25638, 95888, 8268, 7678, 188777,
    168906, 25361, 71054, 70345, 40542, 120844, 7473, 1354, 59684, 1258, 41345, 73008, 24171,
    125160, 184671, 201849, 208783, 28913, 169966, 167257, 149935, 96224, 180175, 80754, 29593,
    78825, 250052, 1481, 29940, 159010, 120411, 78040, 70783, 142021, 229458, 65944, 34536, 60266,
    44976, 50882, 1388, 180205, 60776, 71380, 243702, 184890, 136602, 151996, 147590, 45535,
    125661, 26053, 77252, 115504, 192407, 41459, 47595, 146981, 47156, 141988, 54506, 225455,
    3962, 157079, 113920, 229036, 3528, 107383, 113068, 10733, 96045, 117724, 9042, 18973, 40006,
    229708, 45648, 170475, 136313, 96445, 167998, 82164, 164720, 92776, 100506, 233222, 29880,
    24445, 187873, 54129, 164852, 234108, 100821, 82067, 74137, 148008, 62065, 39252, 129805,
    213020, 4136, 78439, 243224, 225748, 195673, 74558, 243429, 181228, 169596, 233279, 126082,
    222772, 217653, 202250, 143034, 251927, 195861, 236432, 234134, 36942, 239937, 137151, 15657,
    206782, 154301, 189463, 196495, 200551, 149801, 144990, 196660, 257659, 148959, 239763, 76439,
    235806, 238592, 70236, 209088, 149047, 124609, 95782]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 23966, 184559, 16819, 22442, 114167, 225229, 68327, 39897, 167159, 42036, 24042, 167150,
    22421, 84435, 178302, 59248, 97836, 72851, 78908, 207247, 108805, 120755, 124977, 200673,
    84389, 151818, 33635, 22610, 42405, 97548, 70943, 72967, 167264, 60148, 121719, 103035, 46367,
    127129, 135889, 51099, 1156, 120788, 96410, 90711, 175267, 168817, 91732, 86504, 197553, 2059,
    140415, 92239, 149866, 225642, 19274, 88057, 201156, 190296, 194599, 11274, 214598, 3804,
    33848, 121993, 169532, 109139, 172990, 197780, 61845, 200210, 88267, 53437, 12214, 229841,
    258331, 12323, 110957, 129114, 49416, 85463, 58140]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 59118, 23966, 184559, 114167, 105813, 68327, 17303, 42036, 513, 22442, 225229, 24042,
    33590, 16819, 17527, 29442, 76995, 60307, 70943, 72851, 22610, 108807, 167753, 129837, 178302,
    59248, 22739, 119196, 2672, 220832, 167264, 107197, 96106, 151818, 84998, 214598, 145723,
    135889, 51099, 18027, 45199, 96410, 168817, 72967, 91732, 183758, 206272, 172869, 127806,
    51528, 149866, 225642, 73536, 80919, 192556, 92649, 3804, 229841, 13623, 110504, 234693,
    110957, 223175, 144150, 129114, 148940, 207315]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23966, 6824, 184559, 114167, 22334, 22697, 149852, 40272, 29401, 50920, 189680, 127133, 167150,
    33635, 97836, 22421, 126850, 124977, 22909, 22610, 60307, 70943, 25736, 44759, 17947, 44377,
    28056, 1156, 17385, 78908, 167264, 168455, 61246, 33590, 42405, 81484, 68434, 200673, 107197,
    216267, 103035, 214462, 73375, 80919, 67063, 10780, 46367, 135889, 51099, 60179, 7762, 97548,
    91732, 155681, 197553, 255998, 149866, 19274, 179459, 190296, 194599, 61645, 11274, 214598,
    92785, 3319, 33848, 182325, 169532, 172990, 61845, 39148, 128850, 88248, 88265, 62107, 12214,
    209603, 181271, 88762, 36606, 67273, 143525, 222981, 48435, 149060, 230660]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [59118, 23958, 6824, 184559, 114167, 64973, 22697, 225229, 40272, 149852, 29401, 22442, 24042,
    42036, 17303, 105813, 178302, 189680, 22421, 22909, 127129, 17002, 60307, 22610, 119196,
    108807, 173996, 70943, 167753, 207247, 129837, 168455, 33590, 33635, 167264, 107197, 216267,
    175865, 19641, 206272, 127806, 129883, 61242, 195371, 43441, 8438, 45199, 96410, 17888, 40556,
    103035, 183758, 255998, 2095, 247735, 39014, 80919, 194599, 11275, 185339, 3319, 11417, 52329,
    121069, 128850, 18780, 12214, 237637, 261072, 36606, 143525, 186190, 222981, 206289, 143808,
    110957, 234798, 149060]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [16810, 22285, 39793, 23958, 97476, 6879, 95809, 64973, 22798, 76853, 44284, 16912, 155311,
    76865, 225229, 167188, 178302, 28441, 63970, 59494, 124868, 127112, 7047, 167734, 25182,
    72668, 40984, 127334, 17028, 105813, 17083, 68817, 17303, 169966, 59350, 50452, 50466, 78310,
    22632, 7405, 17519, 25420, 147513, 25577, 60197, 167798, 72851, 7306, 182998, 34153, 136283,
    188777, 239197, 167854, 40446, 40259, 210791, 184434, 44976, 41345, 120608, 119196, 120717,
    196902, 50949, 40324, 68087, 996, 194025, 189789, 80754, 18298, 114913, 76995, 45267, 24171,
    184671, 167753, 64316, 211170, 125030, 60748, 19574, 78894, 162256, 113026, 29551, 18027,
    136259, 1336, 50882, 120697, 40309, 69009, 96410, 59684, 175865, 22923, 31989, 34538, 25443,
    78638, 29595, 34397, 45142, 160022, 45168, 95967, 1388, 96224, 120398, 141851, 115301, 164399,
    61400, 129883, 213090, 113323, 222656, 219142, 45432, 91428, 87680, 85855, 40019, 127740,
    192472, 167375, 51507, 9676, 125219, 1540, 227414, 134463, 43644, 77206, 184890, 190032,
    28913, 127806, 179736, 247735, 19095, 216055, 156799, 108944, 8574, 51749, 179716, 45929,
    180952, 99454, 45521, 32251, 178419, 81198, 81207, 146537, 138147, 102752, 74266, 170588,
    3806, 151262, 91313, 151765, 113068, 190225, 108172, 81103, 128645, 74116, 129805, 4136,
    117724, 176776, 60776, 179975, 8704, 218364, 73746, 129827, 203858, 141873, 141905, 106650,
    142104, 2215, 112878, 151946, 136082, 142273, 51797, 73206, 3008, 248390, 201338, 102292,
    146706, 78040, 147590, 89785, 149900, 96179, 140381, 9356, 170729, 10938, 192407, 87818,
    140466, 47377, 140489, 46163, 159816, 125688, 84998, 47595, 146571, 99052, 92474, 99065,
    29880, 125746, 11994, 31057, 203167, 203168, 47218, 12079, 74137, 62065, 10788, 47250, 102659,
    18438, 42199, 151134, 127771, 99396, 145536, 155328, 180937, 174451, 70783, 29648, 60525,
    136313, 151532, 46708, 8639, 40068, 125661, 9832, 73400, 129904, 46763, 9368, 84715, 73553,
    61110, 170500, 92647, 179521, 42482, 200973, 100506, 121955, 23519, 30098, 31737, 175316,
    66514, 145690, 53036, 93304, 106445, 54129, 147818, 122075, 147839, 9582, 241528, 82067,
    10665, 38878, 185072, 112577, 46377, 117711, 9042, 79913, 45648, 184801, 19335, 253381,
    200916, 40585, 162367, 71537, 90021, 73998, 157350, 213280, 158569, 127910, 99633, 113920,
    193743, 91069, 243287, 229841, 54731, 74517, 243209, 196996, 261287, 130460, 74558, 251122,
    88495, 219369, 39341, 147041, 202177, 229895, 199116, 248737, 55186, 145819, 243450, 142649,
    169596, 20606, 210204, 247823, 195833, 252385, 242943, 217621, 88661, 91149, 194889, 77637,
    160143, 13065, 222751, 13159, 69833, 165424, 184098, 217653, 77659, 237244, 143034, 181389,
    167492, 258937, 85329, 218416, 145872, 143150, 13394, 165579, 195861, 138985, 219627, 122830,
    4992, 139050, 116450, 261297, 211366, 152880, 27314, 143278, 236432, 140692, 237133, 195104,
    110504, 160814, 247861, 20981, 241581, 145921, 21024, 93732, 165729, 108639, 48203, 211416,
    160932, 143618, 160954, 234167, 197132, 157193, 162505, 30368, 137593, 21243, 206289, 251028,
    261324, 158145, 169746, 199395, 203108, 234555, 256233, 126235, 21444, 56520, 141557, 244354,
    131688, 244683, 167569, 226711, 162559, 5607, 221078, 14454, 69969, 70528, 97096, 120266,
    219735, 211666, 212625, 230697, 201065, 244591, 104335, 261336, 177710, 139509, 132024,
    247988, 113288, 15047, 37446, 49033, 150800, 212257, 144344, 137231, 211839, 223224]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [238445, 210477, 257822, 212677, 234654, 114075, 94684, 97227, 226883, 144512, 106269, 94840,
    161653, 94857, 139659, 70117, 250669, 238844, 228682, 207165, 223275, 212923, 94945, 126540,
    218867, 156113, 124087, 257064, 63388, 210571, 132916, 248645, 132943, 49334, 97268, 255208,
    95029, 95051, 118656, 166522, 49429, 206961, 205213, 64878, 95203, 16116, 241005, 124333,
    58112, 105447, 16245, 129231, 244014, 154463, 58755, 156305, 182917, 85578, 231171, 208662,
    76728, 84127, 50077, 97430, 255328, 146776, 261359, 226285, 95782]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70282, 16857, 22236, 24996, 50285, 44115, 16819, 39787, 22219, 24001, 114167, 68327, 24042,
    28449, 135854, 22442, 188724, 39825, 167200, 17131, 59248, 245, 76906, 59278, 76894, 42036,
    28556, 17527, 31228, 29442, 134197, 59311, 17472, 159744, 158904, 173957, 72410, 50518, 22739,
    108807, 7678, 60272, 513, 221313, 22610, 22843, 18377, 115151, 29637, 170053, 96119, 1258,
    51061, 18190, 2672, 129328, 51114, 108589, 86214, 19663, 102713, 23180, 71054, 28616, 72913,
    50856, 184646, 7214, 168817, 125160, 89682, 78607, 118699, 167264, 124938, 189792, 44687,
    31523, 208781, 151818, 51668, 159780, 61478, 187926, 192556, 92627, 46183, 61279, 43441,
    38570, 96045, 149935, 44915, 33692, 72967, 168425, 127450, 18141, 97882, 25958, 121748,
    182233, 183758, 149297, 168018, 157436, 45308, 121225, 150036, 121344, 246327, 175138, 73583,
    184510, 164720, 134539, 92776, 46287, 96824, 3411, 200210, 198915, 109474, 228158, 137947,
    101948, 40542, 167257, 7782, 17571, 45049, 115175, 22857, 60087, 61312, 34602, 121719, 40628,
    125434, 40006, 151975, 51660, 180117, 194473, 71241, 1944, 45335, 125257, 73515, 23402,
    137574, 73536, 219206, 26135, 52621, 174694, 221373, 164754, 109123, 169519, 53982, 182290,
    197780, 11415, 24772, 170633, 62022, 198840, 76977, 10733, 80068, 127196, 115895, 74460,
    181228, 245234, 258211, 160610, 116286, 169656, 165509, 143016, 261365, 27266, 155734, 168511,
    252012, 165763, 165804, 93900, 258694, 204701, 192931, 252085, 79414, 107884, 80245, 216948,
    129114, 162600, 15657, 88923, 149801, 76494, 242175, 151785, 203072, 220196, 146395, 209144,
    84200]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30837, 39, 59118, 6807, 17090, 63815, 59327, 167150, 81354, 70929, 203941, 220832, 102075,
    135889, 383, 31364, 189699, 60148, 59163, 50732, 7194, 73142, 90711, 91848, 30972, 22776,
    59760, 19781, 152011, 101655, 149395, 77347, 145723, 12323]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30837, 41, 59118, 6807, 44133, 63815, 59327, 22372, 167150, 33590, 81354, 203941, 220832,
    135863, 102075, 383, 70943, 31364, 189699, 23279, 19275, 68424, 7194, 1354, 19777, 152011,
    96543, 149395, 145723, 41603, 206012, 12323, 253795, 235807]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [30837, 41, 59118, 70567, 63815, 167150, 81354, 70943, 220832, 135863, 33590, 135889, 383,
    73016, 19781, 65848, 50732, 91848, 1354, 129496, 80921, 101655, 115512, 145723, 64594, 236422,
    193098, 12323, 90453, 251927, 154301, 219028, 257659]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [30837, 41, 59118, 6824, 59327, 17278, 403, 31364, 135863, 68424, 73016, 97517, 33590, 1354,
    18973, 129496, 218374, 98286, 32471, 152011, 115512, 82246, 176737, 90453, 50006]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [70280, 30837, 41, 16857, 59118, 39787, 16819, 31188, 50285, 225590, 24042, 22604, 167822,
    59327, 44133, 167200, 76894, 403, 72410, 513, 17440, 39825, 245, 33590, 17278, 28556, 189699,
    159744, 134197, 24001, 212793, 33605, 163932, 59248, 59278, 51061, 84436, 167785, 97882,
    50518, 42036, 22610, 23180, 31523, 102713, 118291, 40542, 170053, 7769, 2672, 129328, 72913,
    50856, 19663, 175138, 73583, 46183, 28068, 183033, 43441, 108807, 38570, 17727, 96041, 200869,
    68424, 45049, 924, 115175, 188661, 1354, 7214, 175267, 22857, 34327, 31364, 1394, 1862, 26413,
    103024, 129496, 51660, 77160, 23279, 149297, 71241, 150036, 81593, 218374, 127476, 167945,
    146699, 23402, 246327, 152011, 188572, 119223, 219206, 115512, 182307, 53629, 96543, 174694,
    77303, 109123, 97670, 169519, 108986, 96824, 76977, 3639, 175355, 206004, 115895, 74460,
    106817, 252527, 220111, 88934, 58071, 252452, 235807, 187257, 84200, 67942]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22236, 6807, 102075, 22372, 117535, 17131, 167150, 135863, 60272, 19777, 1258, 18377, 60068,
    187926, 19275, 52621, 164720, 221373, 149395, 134539, 41603, 173465]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22236, 6807, 102075, 59544, 59151, 117535, 22372, 59333, 59438, 101952, 22777, 44758, 98754,
    28449, 22815, 7229, 8243, 198552, 182256, 187926, 32305, 193098, 105181]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [6824, 22236, 189680, 59151, 65360, 59311, 59333, 212458, 7229, 60272, 98754, 28449, 59438,
    71054, 1258, 18377, 125160, 51162, 72967, 151818, 2776, 198552, 182256, 32471, 221373, 193098,
    90453, 105181]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [6807, 59544, 59151, 22372, 59438, 59333, 65360, 33566, 68792, 101952, 98754, 22815, 44855,
    7229, 8243, 2776, 198552, 182256, 125328, 138132, 147700, 32305, 39959, 85763, 193098, 144792]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70280, 16859, 59118, 33528, 6824, 44115, 50285, 39787, 189680, 72635, 101924, 50290, 24042,
    31196, 63815, 42036, 72410, 135863, 33590, 513, 222461, 158904, 176245, 272, 28651, 17527,
    134197, 59373, 173957, 29639, 7283, 17888, 43424, 60272, 118699, 107197, 135854, 108807, 7911,
    180175, 180205, 25638, 40556, 96045, 8268, 167257, 71054, 125160, 70345, 73016, 124938, 97517,
    97882, 45611, 8438, 149935, 50875, 7678, 120819, 34327, 18141, 44687, 50518, 43441, 101948,
    40542, 17571, 50856, 1354, 60307, 31523, 19641, 61541, 44830, 7473, 60087, 79878, 18973, 1853,
    151975, 84548, 134293, 159010, 1984, 222655, 61478, 121344, 81593, 86332, 98286, 138132,
    80919, 219206, 115504, 167963, 52613, 129978, 82246, 102926, 222678, 254779, 32711, 64594,
    10755, 127196, 93463, 51114, 45049, 119684, 25958, 125434, 40006, 129496, 180117, 206272,
    112468, 108028, 52432, 45335, 120411, 23323, 52473, 23402, 151996, 109221, 217426, 26135,
    221373, 78986, 92421, 169519, 39050, 176737, 134793, 40120, 182290, 135920, 11415, 42745,
    120122, 52329, 121567, 53136, 24772, 18780, 256336, 53326, 26938, 87478, 138257, 2572, 39252,
    12147, 193098, 181071, 243429, 165398, 243889, 190705, 143018, 55573, 90453, 251927, 110311,
    106110, 131105, 116503, 249031, 155730, 168511, 219635, 209440, 143808, 204609, 223011,
    202453, 70523, 241689, 247157, 100633, 178777, 171735, 15657, 95119, 146737, 105180, 149801,
    196660, 148940, 257659, 39587, 252321, 151785, 230351, 209144, 162156, 240873, 207315, 226292,
    105790]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22236, 24996, 114167, 60, 16819, 30850, 167131, 33567, 188724, 24001, 76894, 76906, 28556,
    39825, 22442, 59311, 7332, 22219, 59248, 59270, 29442, 163997, 25361, 2672, 86214, 28449,
    68327, 22610, 1258, 168817, 64033, 159744, 208783, 151818, 150036, 73239, 22739, 170053, 7782,
    167324, 28616, 22843, 129328, 96119, 44832, 89682, 72967, 167264, 121748, 194473, 160387,
    157436, 125257, 73536, 82164, 149394, 221390, 170633, 10733, 148008, 261365, 202250, 178648,
    80245, 76098, 200551, 33922, 76494, 220196]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 22236, 28556, 76894, 22442, 24001, 22610, 38498, 7332, 212458, 39825, 59248, 16967, 17472,
    65360, 28449, 63876, 22739, 68424, 31364, 159744, 216267, 151818, 59311, 17278, 170053, 22843,
    2672, 22759, 72967, 84436, 98754, 163706, 38834, 39931, 42669, 46183, 10733, 68327, 17727,
    200869, 129328, 96119, 1258, 168817, 127166, 89682, 51668, 198552, 157436, 195201, 100447,
    18531, 121225, 150036, 218374, 167945, 102241, 73536, 198331, 246327, 60551, 53629, 164754,
    84743, 159101, 119940, 115895, 74460, 178648, 20907, 199285, 245947, 255098, 129114, 173465,
    175462, 95170, 49835, 84156]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22236, 197481, 24996, 60, 30850, 22330, 167131, 76906, 188724, 127129, 39825, 163997, 22442,
    29401, 59248, 42003, 149852, 150983, 33567, 38498, 31370, 22911, 59311, 68792, 245567, 102206,
    22219, 25361, 29202, 64033, 28449, 167324, 50575, 1258, 22759, 98754, 208783, 121830, 129862,
    73239, 121069, 107391, 7782, 31507, 1205, 45203, 84436, 78825, 157436, 168455, 169903, 189926,
    2165, 150036, 198325, 149394, 61777, 3479, 35572, 142021, 12214, 202250, 251543, 153369,
    200551, 33922, 85462, 76494, 149060]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [197481, 24001, 22330, 22561, 25083, 120527, 76906, 28556, 59248, 149852, 17342, 59438, 38498,
    7332, 150983, 99004, 63876, 50794, 42003, 17278, 68792, 22759, 17472, 102206, 108535, 347,
    7219, 31370, 159744, 51346, 91880, 107391, 28068, 170053, 68424, 98754, 169903, 3685, 38834,
    246327, 121069, 59151, 24107, 212458, 28931, 17727, 68839, 1205, 924, 988, 89682, 128623,
    84436, 126837, 1794, 126896, 214774, 194473, 255998, 198552, 60401, 168455, 61443, 52156,
    32471, 188572, 53629, 149394, 197782, 3518, 69658, 100854, 35572, 198847, 145708, 128889,
    86120, 205579, 202250, 110382, 229551, 199285, 93871, 257963, 211514, 237850, 245947, 250826,
    144054, 58092, 85462, 128530, 242175]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70280, 16857, 59118, 33528, 42319, 6824, 24001, 189680, 149852, 176245, 167822, 25083, 163648,
    24042, 101924, 50290, 59248, 72410, 120527, 28556, 135863, 17278, 403, 33590, 70586, 17208,
    38498, 16967, 59373, 17440, 159744, 150462, 33605, 158904, 28651, 17472, 17527, 59438, 17342,
    212458, 29637, 63876, 59151, 68792, 347, 7740, 59839, 73016, 107197, 17888, 65360, 97517,
    24107, 68424, 22759, 198202, 31523, 98754, 34429, 40542, 100171, 38570, 18053, 120823, 34327,
    84436, 40556, 97882, 28068, 174491, 1129, 86474, 7473, 7229, 125160, 81496, 108535, 91880,
    207391, 200171, 136756, 53629, 222678, 254777, 7745, 164187, 170053, 17727, 96045, 8434,
    17571, 44955, 50856, 50875, 81468, 45256, 188661, 7214, 60307, 33760, 7997, 91666, 18398,
    214774, 195201, 19050, 169903, 204007, 198748, 150036, 169482, 218374, 167945, 146699, 102241,
    38834, 129458, 68854, 98286, 32471, 246327, 138132, 188572, 115512, 9989, 11020, 70440,
    121069, 89940, 32711, 85763, 119940, 18200, 101948, 18897, 40452, 200869, 44830, 129328, 924,
    119692, 141200, 89682, 22857, 126896, 176642, 121756, 64381, 194473, 149297, 198552, 237584,
    61443, 24605, 79763, 222655, 51539, 52473, 52156, 92284, 61054, 240295, 219206, 66832, 182307,
    82246, 109123, 97670, 96343, 53947, 101826, 176737, 3452, 195573, 3518, 52329, 100854, 140514,
    53136, 35572, 53162, 18780, 256336, 52381, 53326, 71666, 53338, 128889, 195371, 43886, 205579,
    193098, 251858, 181071, 165398, 261379, 243889, 142983, 248538, 260640, 90424, 103658, 106110,
    178648, 261404, 199285, 257963, 237850, 245947, 223011, 255098, 196200, 236838, 250826,
    250887, 70523, 232051, 144054, 37267, 100633, 144792, 175462, 166533, 261423, 133054, 57802,
    39561, 255785, 37926, 40185, 128530, 223444, 209144, 84156, 240873, 187259]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [30837, 41, 44115, 76894, 59327, 39787, 50285, 22604, 31188, 513, 31364, 225590, 60272, 90880,
    2672, 134197, 142340, 272, 42036, 108807, 167257, 18377, 175267, 1394, 18973, 40006, 26413,
    81593, 23402, 152011, 119223, 60551, 207105, 77303, 221373, 46183, 3639, 252527, 146737,
    149801, 49835]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [30837, 41, 44133, 33566, 39787, 76894, 59327, 50285, 22604, 513, 163932, 66, 225590, 90880,
    101952, 42036, 7769, 2672, 142340, 59333, 183033, 42234, 108807, 50542, 17980, 30971, 1394,
    26413, 2776, 81593, 182256, 23402, 179515, 152011, 77303, 81968, 39959, 202328, 49835, 203345]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [197481, 44115, 50285, 22330, 63815, 66, 173675, 60272, 150983, 22604, 513, 43424, 31370,
    134197, 51346, 180175, 50998, 124938, 272, 30971, 126837, 18973, 167963, 221365, 33635, 42036,
    45083, 45611, 34581, 1205, 149935, 988, 69062, 17744, 1394, 38742, 40006, 180117, 102689,
    192312, 61478, 39014, 23402, 121436, 80919, 129978, 52841, 11319, 71282, 185188, 156803,
    69658, 147971, 26938, 39959, 142436, 243429, 202250, 152692, 110382, 223005, 144082, 146737,
    257659, 220209, 261432]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 67956, 44115, 66, 76894, 59327, 170021, 22604, 163932, 299, 188735, 173675, 91513, 44428,
    90880, 183711, 225590, 59333, 95872, 129978, 174541, 79736, 142340, 38712, 30939, 17980,
    34581, 30971, 96127, 60009, 76922, 7258, 17744, 18973, 2776, 8746, 2920, 183253, 45973,
    183557, 152011, 207105, 81968, 71282, 102015, 39959, 39981, 20478, 115802, 258330, 202328,
    99780, 110382, 152932, 213625, 223005, 87034, 124231, 203345, 89520]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [70280, 22285, 6824, 39787, 30850, 184559, 16976, 136252, 167129, 33567, 31196, 28441, 127129,
    124876, 163997, 17120, 22697, 42003, 149852, 40272, 167150, 168881, 158465, 167834, 146648,
    170027, 212793, 68817, 50474, 33635, 59350, 363, 40984, 87392, 17440, 81378, 65982, 50937,
    179138, 29401, 31786, 72723, 25493, 50555, 72913, 188777, 245567, 69009, 198057, 68839, 50920,
    120844, 8268, 45049, 17385, 184692, 60295, 86349, 189745, 24171, 29593, 17947, 25298, 96107,
    95888, 167257, 71054, 119692, 78894, 51076, 43940, 189851, 167264, 23004, 25361, 31507, 45142,
    1354, 117572, 34512, 51177, 216267, 127450, 155681, 120717, 73008, 129409, 208783, 118277,
    60266, 76922, 51346, 81484, 65160, 180767, 7762, 197553, 38742, 79878, 51960, 134644, 190032,
    136602, 170475, 87730, 9042, 229708, 164399, 182355, 1514, 157436, 212133, 73181, 125510,
    127811, 114455, 247737, 141868, 2165, 121258, 32111, 77247, 99454, 39014, 155796, 18630,
    201297, 207206, 96449, 187933, 40628, 41092, 201123, 180117, 28746, 149311, 71103, 43617,
    187819, 159010, 92000, 169071, 189926, 120411, 162945, 92569, 73375, 68854, 61065, 101083,
    18973, 114268, 45648, 2033, 24377, 77085, 86332, 184750, 134522, 98296, 212327, 185019,
    151163, 179459, 192407, 113909, 46891, 82297, 26685, 66924, 82348, 92776, 41290, 92461, 81947,
    53878, 3383, 176887, 87931, 107337, 180131, 61993, 244600, 213188, 190276, 86596, 61242,
    100821, 54233, 3596, 62047, 169101, 251778, 26071, 73389, 239004, 118472, 102524, 86624, 9390,
    25855, 192513, 52621, 129978, 101151, 87826, 61661, 174550, 52236, 136887, 142373, 163404,
    11216, 71279, 32578, 117873, 74264, 185339, 40585, 26210, 130314, 11334, 32619, 26793, 109139,
    68893, 35078, 209876, 61917, 54053, 185189, 125744, 61967, 53115, 62015, 11480, 96910, 185402,
    164852, 142021, 93015, 175984, 107391, 138277, 88265, 10780, 3639, 39260, 93130, 32392, 90741,
    170368, 60551, 167998, 20018, 9957, 194599, 149394, 47439, 212490, 243795, 46196, 106712,
    64482, 77384, 69322, 160426, 213047, 66948, 3315, 167386, 141964, 120102, 74308, 154779,
    43969, 84743, 145518, 11417, 194114, 26848, 93362, 121101, 147988, 125395, 67091, 122234,
    77473, 20484, 9602, 82682, 30271, 91389, 70803, 12214, 209603, 181037, 176968, 74572, 77540,
    198120, 138634, 199016, 202112, 54995, 261445, 155963, 192723, 152386, 160513, 125923, 198671,
    199116, 55172, 145819, 228886, 165327, 242056, 181228, 209192, 130791, 261468, 248429, 258564,
    247819, 12920, 13082, 110143, 244435, 215121, 236771, 145869, 217653, 128126, 13244, 62459,
    88762, 4838, 67273, 91180, 67290, 171294, 251927, 23693, 260798, 190825, 222516, 260392,
    212150, 253727, 249031, 179816, 168511, 171387, 116531, 258653, 140735, 137077, 235984,
    240486, 213118, 153012, 190972, 181508, 75164, 160171, 193863, 93653, 186089, 72001, 261485,
    239929, 13895, 261499, 239364, 143525, 234806, 240523, 156855, 179340, 56110, 56117, 21075,
    193926, 160968, 72016, 158054, 217151, 158775, 254549, 236394, 261518, 261324, 131553, 14228,
    241917, 110965, 233519, 143995, 261529, 232215, 186256, 186301, 246639, 32947, 206637, 261536,
    5606, 230036, 128256, 224844, 80299, 212625, 33223, 49416, 49446, 76078, 253795, 57683,
    261563, 57696, 85396, 233990, 28342, 255760, 245861, 197338, 236170, 57802, 220934, 49628,
    238953, 230244, 148877, 160048, 238113, 176166, 174218, 77846, 156544, 141036, 144971, 101553,
    254134, 41828, 214139, 235783, 224241, 95360, 148959]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [58116, 97378, 159722, 221200, 128497, 145070, 161872, 105505, 58274, 172495, 258753, 208635,
    58460, 169321, 76494, 149060, 166933, 234058, 228821, 210675, 209126, 222061, 252988, 141181,
    146521, 154525, 16742, 84305, 89651, 59057]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16810, 24996, 68778, 60, 22334, 6842, 22219, 50285, 77906, 95809, 39825, 101924, 189680, 84,
    22308, 28449, 150453, 6999, 25182, 6932, 86141, 167785, 135891, 193202, 76853, 16933, 17083,
    44434, 95951, 59278, 398, 22421, 126850, 184434, 168942, 76904, 200667, 7690, 613, 81405,
    118703, 34248, 97517, 97836, 189717, 45221, 45267, 127152, 41345, 238962, 78908, 91767, 44759,
    31846, 44377, 125070, 50882, 22857, 72474, 70723, 80822, 31495, 86179, 25443, 25941, 180175,
    140415, 125674, 28566, 65944, 38592, 1156, 120775, 97548, 40935, 18090, 157213, 180205, 91732,
    179957, 69209, 29940, 79579, 119870, 255998, 198072, 121830, 66317, 198325, 96487, 9356,
    192632, 211325, 18176, 51099, 40324, 25884, 120788, 7473, 60272, 125152, 18007, 66646, 33648,
    9617, 45631, 77204, 167907, 65402, 19063, 179480, 130268, 52151, 225634, 179454, 184798,
    142157, 19291, 61541, 61645, 92785, 90978, 211226, 43726, 82434, 127690, 52364, 160463,
    234676, 234108, 38861, 82610, 4134, 28616, 18377, 25958, 125434, 176774, 184846, 85853, 79893,
    150028, 213207, 219125, 119883, 134495, 190058, 34707, 98202, 19091, 160089, 32249, 219206,
    19984, 146537, 190296, 26622, 221373, 82256, 33848, 182325, 85866, 145674, 3411, 169532,
    179993, 125715, 42710, 172990, 39148, 35612, 128850, 157382, 52373, 53327, 88235, 10650,
    226482, 118348, 3631, 64594, 148008, 127003, 62107, 31595, 91042, 130411, 225748, 152256,
    243429, 185495, 83000, 67169, 181271, 225824, 252470, 250491, 126051, 241879, 251197, 55573,
    195861, 149519, 239898, 258284, 219636, 201434, 222981, 161013, 174121, 232537, 143976,
    231475, 227144, 127254, 238478, 259831, 117022, 166525, 261583, 154255, 85363, 111787, 105180,
    33922, 203043, 239835, 166724, 97787, 222009, 259901, 22072, 145371, 162179, 42166, 133921,
    259144]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 64929, 65816, 29133, 188241, 244, 188724, 7105, 50349, 39897, 17115, 43424, 167799, 203135,
    60179, 81649, 90688, 40422, 78580, 60087, 65892, 101623, 73543, 78308, 40542, 31331, 18237,
    96210, 60332, 124977, 60148, 34726, 164477, 73400, 28056, 78743, 51476, 60197, 200701, 167324,
    22952, 45203, 193561, 18141, 60173, 206273, 163373, 121335, 87781, 23485, 214598, 151195,
    121676, 46367, 47236, 242910, 252300, 159921, 105152, 199812, 257659]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [64929, 50349, 65787, 188724, 155311, 7105, 17115, 43424, 78308, 60179, 96210, 78582, 40422,
    60087, 168455, 40542, 31331, 200869, 124977, 107197, 80764, 97882, 66175, 34726, 163373,
    164477, 73400, 201785, 121676, 46367, 28056, 60205, 167324, 1205, 51114, 45203, 1384, 140320,
    18141, 168018, 79913, 136313, 26053, 46742, 134355, 23485, 46301, 217106, 61845, 109439,
    24445, 98827, 187873, 106445, 54129, 88011, 195371, 10788, 213020, 165299, 207219, 138923,
    48286, 227165, 257659, 187211]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [64929, 65816, 29133, 65787, 244, 167799, 60179, 81649, 96210, 119815, 91607, 90688, 18016,
    31331, 65892, 168455, 33628, 45611, 7782, 1205, 22952, 207338, 63902, 124977, 151137, 206273,
    29965, 34726, 73543, 32641, 201785, 88272, 28056, 78739, 95872, 51476, 200701, 167324, 18237,
    45199, 45203, 193561, 120666, 17910, 40556, 170348, 140383, 87781, 134355, 23485, 96527, 9923,
    82241, 3271, 151195, 109439, 88011, 195371, 121676, 165087, 4098, 71711, 247804, 165299,
    207219, 221591, 252300, 159921, 48286, 198007, 30471, 105152, 199812, 16332, 187211]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [167722, 65787, 244, 7062, 43424, 81649, 96210, 147574, 40422, 59685, 24101, 40542, 1205, 22952,
    207338, 63902, 193561, 107197, 29965, 168455, 225212, 46742, 73400, 134355, 7072, 28056,
    78739, 95872, 51476, 18016, 60197, 200701, 18237, 25567, 1388, 84633, 70649, 120666, 40556,
    120360, 206273, 79913, 71410, 170348, 129458, 73543, 26053, 114383, 87781, 23485, 96527,
    113407, 222410, 3271, 61845, 109439, 24445, 98827, 187873, 96892, 85201, 165299, 207219,
    256743, 221591, 253202, 257659, 206199]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16810, 22334, 60, 44115, 22219, 50285, 95809, 22561, 101924, 50290, 135854, 135863, 16933,
    40422, 150453, 78308, 189680, 25182, 63815, 22421, 17083, 59278, 187717, 76906, 158904,
    169966, 28056, 97836, 43424, 81405, 70649, 126805, 40446, 68434, 65944, 25941, 25884, 44830,
    45221, 168906, 25567, 149935, 41345, 70723, 193047, 97517, 97882, 19574, 96045, 40309, 120819,
    17822, 18090, 157213, 180175, 124938, 18141, 40556, 38592, 8438, 34536, 120775, 60307, 7911,
    107197, 80764, 29940, 66175, 150036, 217315, 65929, 25894, 1258, 50882, 149265, 117724,
    147629, 18956, 103035, 78825, 243702, 255998, 168455, 65402, 121830, 173770, 73400, 53602,
    45611, 28566, 18176, 40542, 60205, 1205, 7473, 125160, 180205, 125438, 115287, 19641, 8523,
    28913, 2095, 225212, 78040, 136313, 179454, 138132, 46742, 61541, 129622, 80919, 219206, 9348,
    134355, 221373, 78986, 19335, 54506, 225455, 109439, 98827, 127690, 190132, 52364, 121069,
    198847, 32711, 26938, 138257, 226480, 64594, 60272, 1388, 79628, 25958, 149293, 127771, 51838,
    61519, 32048, 115504, 217426, 167963, 19984, 146537, 211260, 222410, 93255, 97668, 11274,
    74274, 90978, 176737, 3411, 141988, 187873, 10483, 35631, 234108, 119030, 145708, 241528,
    82067, 87478, 195371, 213020, 231228, 91042, 229838, 103166, 243429, 85201, 142670, 252490,
    185678, 233279, 252470, 74806, 251197, 165535, 221591, 55573, 138923, 150167, 256392, 195861,
    5070, 113530, 258284, 236432, 261597, 250201, 110693, 222981, 143808, 235369, 232537, 126235,
    176572, 227165, 37299, 194637, 220111, 105180, 15848, 234790, 105389, 246914, 257659, 85462,
    27806, 27814, 76439, 182881, 145192, 179022, 205431, 200048, 254497, 50041, 162179, 234390]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [24996, 68778, 97476, 6842, 76853, 39825, 272, 7105, 188724, 613, 84, 86141, 50518, 127396,
    168942, 221313, 50575, 200667, 173957, 184434, 164050, 45203, 40259, 78908, 80822, 44759,
    31523, 201849, 44377, 51099, 31331, 96224, 22857, 7690, 19063, 52151, 121344, 155311, 7782,
    31997, 45267, 40935, 180736, 140320, 60087, 184857, 140415, 78936, 164477, 198325, 19291,
    61645, 39148, 62107, 46367, 82610, 4134, 28449, 31495, 167324, 51114, 127152, 72474, 200673,
    9617, 151975, 150028, 219125, 105939, 102292, 23402, 125661, 142157, 81198, 190296, 92785,
    33848, 182325, 35521, 73998, 172990, 71595, 157079, 218394, 128850, 157382, 88235, 10650,
    10665, 10788, 67169, 5331, 176046, 246028, 154255, 33922, 239839, 166724, 239763, 151785,
    187211, 22072, 175549, 230660]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [197481, 24996, 97476, 272, 64973, 76853, 68792, 31467, 50518, 44284, 17002, 72414, 221313,
    225229, 118703, 34327, 28651, 184434, 31523, 59311, 50452, 33590, 29202, 45203, 78621, 196902,
    120349, 140320, 167753, 175865, 24101, 51114, 50575, 7678, 70345, 207247, 201849, 53780,
    42733, 113920, 28449, 43443, 167324, 31997, 96224, 210791, 180736, 60087, 227414, 52151,
    121344, 198325, 81198, 100506, 113068, 155311, 119196, 173996, 25443, 127166, 22632, 17888,
    121109, 108909, 40019, 151975, 183758, 119991, 129883, 19095, 81593, 70783, 125661, 19291,
    140381, 129904, 172938, 82164, 96690, 42482, 170588, 47595, 121955, 200916, 233222, 71595,
    157079, 19417, 3528, 128850, 157382, 10788, 82610, 102985, 88322, 181071, 243224, 74558,
    237637, 186190, 70523, 196495, 85958, 33922, 239835, 241133, 158275, 248043, 149047, 151785,
    248103]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167722, 24996, 68778, 77906, 6842, 6999, 44434, 17002, 7062, 193202, 6932, 613, 76853, 86141,
    65787, 72414, 221313, 398, 200667, 184434, 84, 207338, 44759, 200701, 22952, 175828, 44377,
    7072, 95872, 50575, 59685, 40935, 66646, 147574, 53780, 24101, 34248, 159577, 78908, 121840,
    198325, 19291, 61645, 3271, 39148, 234676, 51099, 40324, 1156, 40452, 31495, 28616, 18237,
    127152, 22857, 120360, 184846, 184857, 150028, 119991, 71410, 167907, 219125, 129883, 2882,
    19095, 52151, 170348, 87781, 96527, 119759, 92785, 33848, 172990, 19417, 52329, 218394,
    128860, 157382, 180927, 53326, 229880, 212382, 127254, 166525, 154255, 214014, 148835, 239835,
    241133, 166724, 248079]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167722, 24996, 97476, 64973, 6999, 44460, 68792, 7062, 86137, 65787, 17345, 221313, 17002,
    213131, 84, 72414, 184434, 101952, 50452, 44377, 31467, 78621, 196902, 120349, 175828, 7072,
    24101, 50575, 96224, 84436, 60149, 59957, 175865, 117711, 53780, 31495, 17972, 31989, 34327,
    78908, 198202, 147574, 188801, 61645, 207439, 39221, 234676, 119196, 43443, 1156, 40452,
    173996, 59685, 25443, 180736, 17888, 126843, 120360, 121109, 85855, 150028, 119991, 167907,
    129883, 19095, 102511, 70783, 128943, 125661, 184798, 145657, 19291, 140381, 82246, 119759,
    42482, 3271, 29853, 115578, 233222, 46301, 173123, 3976, 19417, 218394, 125778, 128860,
    157382, 180927, 10650, 27399, 161179, 127254, 156517, 85958, 160207, 241133, 83848, 111866,
    249984, 248043, 248079, 161986]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167722, 68778, 22334, 6842, 22219, 60, 22235, 22798, 77906, 189680, 180709, 22308, 244, 65787,
    6932, 150453, 64987, 6999, 72655, 86141, 84, 193202, 7062, 44434, 24101, 44393, 29492, 184434,
    28056, 97836, 86055, 45221, 50612, 76904, 134087, 613, 81405, 176598, 17017, 7072, 200701,
    65944, 96210, 84633, 89728, 30907, 189717, 158495, 87615, 34248, 721, 66646, 18016, 25884,
    44943, 22952, 127152, 18007, 180106, 17687, 149968, 174430, 44759, 145466, 44377, 63902,
    192250, 80822, 179957, 28931, 40452, 31495, 66272, 129317, 125070, 125160, 22857, 193561,
    120666, 78908, 33648, 40556, 119870, 147574, 29965, 1156, 40309, 50875, 97548, 59685, 120800,
    1388, 42079, 17554, 157213, 175828, 91429, 45631, 168455, 219125, 98202, 140415, 121840,
    108894, 149255, 73543, 87781, 217440, 19403, 190140, 18176, 8438, 1205, 81649, 41345, 18090,
    25958, 85853, 184857, 79893, 151137, 206273, 150028, 147440, 108926, 255998, 121830, 66317,
    130268, 170308, 32411, 102250, 129458, 51625, 29802, 61645, 113407, 96623, 112508, 146955,
    146961, 3269, 42525, 74274, 211226, 43712, 179993, 125715, 109439, 98827, 24723, 127690,
    102574, 108674, 234676, 180927, 34925, 51099, 18237, 25894, 32071, 149265, 176640, 176774,
    184846, 169543, 9617, 71410, 184893, 167907, 34707, 225212, 34734, 170348, 175552, 184798,
    26053, 23090, 81765, 92589, 101025, 80008, 81203, 164712, 196940, 32260, 19984, 146535, 23485,
    96527, 211260, 138415, 9983, 138440, 221365, 11031, 222410, 82256, 117851, 197820, 120028,
    81241, 61160, 52782, 134585, 115720, 46227, 99570, 9471, 41299, 33848, 71531, 85866, 26233,
    117897, 52940, 3411, 169532, 172990, 32626, 61845, 39148, 82434, 32641, 96882, 71325, 82484,
    128860, 60641, 217500, 30241, 91042, 185495, 220381, 142570, 229880, 199128, 261240, 91096,
    225824, 215112, 207219, 250491, 13102, 241025, 219506, 74806, 221591, 221642, 258284, 252300,
    212382, 119503, 143415, 222920, 135308, 253869, 171489, 13934, 248179, 211497, 222981, 198007,
    232537, 14270, 231475, 212843, 127254, 14393, 261583, 154255, 85363, 15848, 238133, 175117,
    186970, 166703, 232189, 97787, 182881, 16332, 222009, 206199, 38211, 141736]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16810, 64929, 24996, 101924, 70620, 65816, 50285, 135891, 29133, 28449, 126850, 33628, 76853,
    25182, 167785, 167799, 70723, 60179, 24323, 50882, 7690, 72474, 180205, 91767, 77204, 121217,
    28167, 38592, 45199, 25443, 50634, 180747, 91732, 97517, 398, 28616, 120788, 65892, 198072,
    1957, 45321, 190058, 100978, 198208, 9356, 19304, 134355, 82241, 182325, 90978, 200210,
    201785, 82456, 165066, 247804, 67169, 126051, 249081, 78471, 186801, 33922]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16810, 24996, 101924, 44460, 65816, 29133, 50285, 221313, 126850, 25182, 167785, 25577, 70723,
    70649, 180205, 124938, 77204, 38592, 7473, 50882, 50634, 17822, 91732, 97517, 8523, 9348,
    134355, 97668, 398, 28616, 60062, 25567, 60272, 7911, 180175, 107197, 149285, 127771, 198072,
    100978, 19304, 182325, 176737, 82456, 234108, 18780, 85750, 74431, 243429, 142670, 251197,
    253202, 27399, 5312, 186801, 214014, 233898]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [6797]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [6797]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167722, 68778, 44115, 22330, 22219, 60, 22235, 101924, 50290, 22561, 22291, 189680, 135863,
    44460, 418, 244, 65787, 17002, 180709, 6999, 135854, 221313, 172727, 84, 7062, 68792, 163648,
    86137, 43424, 187717, 28056, 44393, 7072, 24101, 72414, 158904, 40892, 126801, 101952, 19574,
    189095, 81405, 17345, 25577, 184234, 76904, 40452, 87409, 45221, 41345, 158495, 38592, 68306,
    63902, 22952, 25567, 60757, 59957, 18016, 34327, 180175, 107197, 175828, 33648, 126843, 44377,
    975, 31495, 50575, 120800, 192250, 40556, 1817, 51099, 44830, 18237, 60062, 40309, 59685,
    125160, 137822, 120823, 34375, 78908, 124938, 147629, 85855, 8523, 147574, 168455, 121830,
    42627, 127577, 160371, 149255, 53780, 19417, 52329, 1156, 8438, 25894, 32071, 1205, 50875,
    97548, 18090, 176640, 169541, 255998, 184893, 28913, 140415, 9245, 73231, 174269, 129630,
    80919, 87781, 134355, 138440, 61645, 221365, 11031, 197810, 61150, 96623, 146965, 185160,
    134768, 3271, 207439, 46301, 211226, 109439, 187873, 92970, 218394, 127690, 234676, 180927,
    18780, 236667, 18176, 44943, 64274, 149935, 1388, 79628, 192275, 150028, 127771, 147440,
    108926, 119991, 84550, 71410, 167907, 121840, 128943, 160089, 175552, 173770, 184798, 26053,
    115504, 19304, 164712, 107309, 96527, 159816, 222410, 117851, 170679, 66906, 61160, 52782,
    2424, 115720, 20184, 97668, 11274, 46227, 99570, 52833, 29845, 31382, 176737, 113874, 54498,
    225455, 125778, 102574, 10501, 35631, 128860, 231228, 222189, 261612, 197636, 242833, 64635,
    250475, 229880, 224314, 171016, 165221, 235745, 185678, 224048, 13102, 251197, 165535, 221591,
    258284, 261628, 119503, 13934, 27399, 43007, 222981, 5469, 161179, 127254, 156517, 30664,
    184025, 214014, 148835, 95254, 15848, 249312, 137340, 257432, 197347, 83848, 234790, 105389,
    58092, 85462, 249984, 182881, 208614, 206199, 248079, 179022, 146361, 233898, 172570]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16810, 6842, 77906, 25182, 22798, 150453, 200701, 97836, 65944, 613, 44434, 40422, 17017,
    66272, 184434, 87615, 6932, 193202, 70723, 145466, 40542, 25884, 50882, 22857, 157213, 66646,
    97517, 219206, 9348, 112341, 96210, 60272, 60307, 127152, 34248, 193561, 180205, 149265,
    25958, 91429, 184857, 66175, 219125, 2882, 73543, 51625, 92589, 101025, 19984, 146537, 23485,
    92785, 33848, 71531, 32626, 61845, 39140, 234108, 34921, 85750, 91042, 243429, 185495, 241025]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16810, 97476, 25182, 17017, 173675, 50505, 120349, 169966, 127334, 213131, 40422, 18218, 34483,
    31429, 65944, 26378, 31989, 18325, 150983, 78621, 40542, 96045, 173996, 60307, 50882, 96224,
    157213, 118440, 84436, 97517, 184855, 102693, 188801, 219206, 9348, 68074, 60205, 34538,
    180205, 91428, 9617, 81694, 170422, 2882, 217315, 102292, 78787, 78040, 206451, 145657, 92589,
    82246, 42482, 115578, 173123, 234108, 147461, 243429, 206899, 85958, 214059, 161986]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [6797]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [169376, 173675, 188735, 50505, 102076, 127334, 26378, 1025, 213131, 50612, 6932, 34005, 40422,
    84402, 7185, 112341, 70914, 87615, 206402, 115044, 149968, 31429, 72655, 18218, 18325, 150983,
    7927, 145466, 184855, 39905, 18200, 28931, 40542, 173968, 34538, 188654, 34483, 120666,
    189191, 184717, 189203, 211265, 85750, 68074, 41124, 96045, 86055, 60307, 7539, 207067, 84436,
    176774, 184846, 102693, 125246, 2882, 42591, 78787, 174671, 89845, 51625, 92589, 101025,
    53602, 146535, 165037, 96323, 73631, 3229, 10134, 47119, 146993, 52319, 61845, 173123, 224411,
    125817, 148041, 54961, 122505, 150125, 157752, 190951, 216406, 32908, 189449, 161986]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167722, 6824, 16866, 41968, 22330, 135854, 22561, 6974, 221313, 17002, 40422, 135863, 124868,
    17120, 149852, 16946, 163648, 167834, 468, 84402, 34005, 27956, 68792, 72414, 50452, 40255,
    127334, 179840, 118681, 97916, 145484, 158896, 126801, 100756, 63959, 40491, 150983, 40438,
    120607, 7405, 213131, 72772, 17527, 187717, 658, 34275, 31989, 32071, 17729, 25567, 18003,
    34327, 72458, 72749, 45611, 60205, 38592, 81468, 222613, 60258, 173996, 76922, 81496, 73008,
    7927, 18176, 184692, 119196, 78617, 17888, 216267, 68083, 1388, 180175, 117568, 84436, 60149,
    7938, 28068, 40452, 8438, 149935, 129317, 120823, 96224, 113588, 97517, 96045, 68839, 136259,
    7473, 60307, 34483, 124938, 207356, 198202, 50949, 44830, 72927, 196902, 51346, 18158, 40465,
    118283, 100146, 69062, 50575, 73055, 34538, 40309, 59839, 22759, 114921, 117711, 19641, 71388,
    1889, 168455, 61404, 2095, 114455, 164692, 164509, 155798, 102314, 120360, 118463, 117724,
    147629, 91428, 18956, 141849, 146432, 180269, 255998, 134644, 60401, 1564, 91880, 65402,
    136602, 127792, 129883, 141905, 2096, 77047, 176809, 138326, 69273, 102292, 39014, 70783,
    19228, 84863, 109221, 97936, 160089, 8620, 187933, 157440, 33818, 92685, 66450, 84991, 138500,
    69565, 52782, 77407, 121971, 130302, 127859, 3479, 173123, 52329, 53115, 229036, 187873,
    62015, 19454, 187919, 40624, 180775, 85855, 1862, 151975, 76944, 45617, 24377, 125501, 51539,
    189926, 151930, 156799, 45735, 52048, 138047, 213090, 113323, 137564, 182382, 64444, 19803,
    92284, 129458, 46661, 76961, 46708, 70884, 96183, 53580, 185019, 92397, 138440, 149394, 11020,
    35358, 190185, 61150, 11260, 125688, 96690, 53780, 147806, 41309, 29853, 146571, 233222,
    162367, 26810, 158934, 217385, 167402, 3918, 69348, 54010, 85043, 11453, 137641, 3518, 85738,
    195426, 69658, 182464, 52381, 119030, 26938, 100551, 1853, 183758, 2016, 3685, 193651, 19095,
    120411, 142104, 1706, 118322, 68099, 46507, 125132, 71255, 106629, 180952, 23365, 198210,
    140381, 129630, 179882, 115504, 179459, 53602, 25855, 114413, 54338, 73413, 9957, 65481,
    78087, 3139, 66906, 246362, 68641, 81947, 3319, 182444, 46301, 176737, 66514, 61777, 85012,
    180908, 169910, 24445, 147971, 121069, 24772, 54541, 157382, 138238, 18780, 18817, 53326,
    81699, 175922, 52069, 150519, 219142, 51797, 96154, 145642, 107758, 98286, 9404, 232899,
    159818, 82246, 109123, 84998, 218633, 53021, 200128, 35572, 53162, 35631, 53260, 185442,
    30263, 134894, 130336, 240967, 54640, 195640, 261646, 170827, 219252, 205803, 218719, 193098,
    157556, 198972, 74535, 181071, 243429, 176993, 254835, 12423, 62258, 150084, 165158, 198567,
    261650, 193127, 235885, 64661, 250469, 224190, 142513, 202140, 116170, 256382, 251417, 260486,
    257080, 109845, 253020, 151366, 202177, 12691, 228866, 109951, 244621, 36138, 224102, 55270,
    142704, 209192, 261468, 36247, 209985, 4699, 36288, 190652, 217603, 242943, 150125, 142918,
    20643, 20671, 55464, 251745, 222762, 152588, 74827, 165535, 202250, 152692, 67309, 140644,
    13591, 112883, 261404, 261670, 110387, 55716, 236432, 260225, 249928, 143285, 131193, 114008,
    152944, 213623, 75135, 261686, 231469, 181459, 139213, 135242, 256842, 213118, 143398, 241609,
    119503, 160171, 119273, 204516, 135308, 211406, 186124, 93714, 255060, 108340, 249551, 250201,
    251453, 48203, 158765, 56110, 227714, 48320, 255394, 157137, 103991, 225066, 183643, 211514,
    143805, 158104, 143808, 5461]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [255574, 223011, 232514, 126222, 236838, 14210, 204666, 5512, 157045, 252043, 70523, 75253,
    32908, 233529, 126283, 94406, 261709, 261719, 75605, 216679, 239276, 243548, 132257, 5943,
    196310, 70020, 199516, 132395, 234834, 148725, 211815, 248925, 261175, 239559, 243758, 155711,
    254440, 126317, 234654, 243024, 249753, 254054, 244715, 123816, 172022, 186571, 261732,
    251682, 139985, 33223, 199765, 191784, 101547, 33289, 85408, 261751, 49535, 133185, 189572,
    227901, 214014, 196523, 85958, 238561, 220934, 261770, 249312, 137340, 135673, 57942, 149737,
    226178, 87168, 155073, 256735, 261041, 241133, 234790, 257659, 67782, 148951, 232685, 105478,
    124391, 259087, 67886, 112163, 206199, 248043, 40201, 38133, 21934, 255286, 145192, 215733,
    166855, 206248, 149047, 179022, 226264, 58509, 218496, 128530, 192104, 41907, 255298, 241405,
    240339, 250765]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16810, 70280, 33528, 22219, 30850, 60, 97476, 22285, 44115, 33567, 28441, 170027, 38498, 64973,
    25182, 158465, 101924, 31276, 78308, 42003, 22291, 40984, 63815, 127129, 17028, 33590, 33635,
    31467, 169966, 43424, 24101, 95809, 120608, 637, 51076, 189680, 29401, 184434, 50290, 59350,
    7498, 81378, 50937, 120349, 180205, 8268, 70345, 31523, 16912, 125160, 193061, 7911, 50882,
    17440, 107197, 19574, 71054, 22632, 175865, 126837, 40556, 25894, 60757, 33760, 50998, 1794,
    170422, 61541, 80919, 82067, 167257, 1205, 50555, 45168, 79628, 176642, 18973, 229708, 119991,
    218364, 19056, 216055, 52473, 170475, 175556, 61065, 138132, 98296, 118472, 219206, 129904,
    167998, 78986, 96343, 42482, 170588, 100506, 54498, 39122, 19417, 127690, 142021, 256336,
    145708, 87478, 28566, 40542, 7762, 1129, 1354, 25443, 121109, 9042, 78825, 189894, 164399,
    127771, 149311, 112468, 28913, 1984, 169903, 2148, 2165, 23323, 32213, 51838, 32042, 136313,
    125661, 156623, 145657, 167963, 117835, 52621, 129978, 221373, 92647, 121955, 200916, 115578,
    196893, 43969, 225455, 42745, 234110, 61202, 180927, 198847, 32711, 107391, 12212, 243224,
    74558, 88495, 39341, 147041, 4475, 242056, 185678, 4593, 116202, 181228, 255492, 68213, 36328,
    243889, 114735, 20792, 242271, 106110, 13678, 93510, 209440, 158145, 161179, 105180, 160207,
    58092, 144990, 85462, 158275, 159362, 182083, 50006, 146279, 238221, 58460, 149060, 250032,
    182923]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [39793, 59118, 23958, 50285, 272, 76853, 167129, 63876, 178302, 193209, 76906, 136252, 72668,
    163997, 39865, 17947, 155311, 50518, 45203, 7678, 1258, 167854, 29593, 98754, 120844, 31507,
    69009, 59684, 60272, 157213, 60087, 129862, 81593, 78040, 102752, 65160, 40324, 167324, 45267,
    41345, 51960, 84548, 8704, 227414, 157436, 134293, 121830, 121344, 217315, 73239, 184750,
    81198, 146537, 47595, 145518, 98827, 113068, 251140, 221591, 143034, 55573, 258937, 93895,
    206289, 97351, 239835, 196660, 124333, 146361, 248103]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [39793, 59118, 24001, 66, 23958, 272, 28884, 76853, 17342, 67956, 173675, 72668, 39865, 150462,
    17472, 29595, 8229, 50518, 98754, 178302, 155311, 28931, 170053, 17727, 59684, 60272, 40940,
    167854, 157213, 81198, 68424, 60062, 65846, 69009, 924, 45267, 159744, 40006, 151134, 194473,
    102689, 8704, 127527, 134293, 247735, 106650, 220606, 89825, 164798, 52841, 41496, 89940,
    113068, 205579, 258937, 139050, 27314, 232051, 247157, 144082, 148940, 49999]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [59110, 66, 22235, 23958, 184559, 180709, 6999, 173675, 163997, 81405, 29593, 167129, 68078,
    76906, 101952, 84, 17472, 157213, 96107, 31507, 120844, 18218, 59646, 45049, 59685, 60272,
    1817, 174269, 11031, 1156, 95888, 17972, 45221, 18927, 7506, 208783, 114336, 102689, 147574,
    121830, 188801, 92000, 162945, 184750, 128943, 89825, 184798, 32048, 211261, 47439, 20184,
    99596, 23105, 74308, 87931, 145518, 125778, 39221, 147461, 254708, 221591, 143032, 179816,
    55767, 43007, 93895, 156517, 221200, 128497, 76494, 146361, 209126]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [39793, 59118, 24001, 66, 22235, 50505, 180709, 67956, 150462, 17342, 173675, 188735, 167129,
    72668, 39865, 31429, 8229, 179039, 17472, 84383, 29595, 68078, 98754, 66878, 28931, 59685,
    40940, 167854, 347, 18027, 17727, 68424, 975, 60062, 65846, 924, 45267, 7506, 155464, 51960,
    194473, 102689, 216106, 225212, 92000, 162945, 220606, 78787, 184750, 89825, 184798, 89901,
    101826, 3953, 159833, 130101, 89940, 206890, 147461, 177122, 217805, 232051, 247157, 148793,
    156517, 255760, 214059, 37890, 248079, 161986, 182167]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16810, 70280, 59118, 33528, 67956, 39793, 24001, 66, 44115, 64973, 176245, 28884, 101924,
    42003, 78308, 188735, 38498, 120527, 25182, 95951, 17342, 150462, 95809, 63815, 63970, 189680,
    72668, 17028, 173675, 39865, 22401, 84383, 33590, 637, 120608, 33635, 31976, 7506, 50290,
    169966, 17440, 51076, 8229, 17472, 29639, 98754, 178302, 45168, 167854, 159744, 29595, 170053,
    40940, 107197, 68078, 7745, 28931, 91645, 125160, 18053, 7258, 31523, 126837, 347, 95872,
    18027, 68424, 60062, 1129, 988, 1354, 78638, 45267, 17744, 72896, 187767, 175865, 246327,
    87478, 44943, 164270, 60757, 50875, 160022, 25443, 176642, 66670, 87680, 18973, 18472, 38664,
    102689, 192312, 92132, 1624, 169903, 52473, 220606, 99454, 38834, 40669, 156623, 184798,
    51889, 25816, 178419, 170729, 47432, 92647, 242793, 61869, 35840, 185188, 125746, 91462,
    11994, 180927, 18799, 89940, 147839, 71666, 53338, 151765, 107391, 113068, 45083, 76995,
    40542, 38570, 17727, 22923, 17980, 64125, 34581, 65846, 38892, 924, 86474, 30971, 18438,
    38742, 193079, 119959, 129496, 164399, 43604, 115347, 209261, 151134, 9676, 194473, 127771,
    179975, 198552, 60836, 129827, 28913, 121209, 125510, 222655, 23323, 86423, 127587, 125661,
    89825, 145657, 121436, 188572, 9832, 66836, 81207, 129978, 170500, 78986, 179521, 96343,
    42482, 41290, 200973, 100506, 47111, 121955, 200916, 41496, 11946, 101826, 3452, 53036, 35862,
    3953, 31048, 179265, 222678, 140514, 130101, 185047, 19498, 112412, 112427, 212417, 198847,
    256336, 32711, 205579, 147461, 12147, 190363, 12255, 74558, 200293, 88495, 39341, 147041,
    237082, 261379, 74727, 243889, 185785, 258937, 202301, 139050, 99780, 110382, 20885, 229551,
    27314, 64740, 20981, 217805, 257963, 223005, 245947, 158145, 232051, 247157, 202493, 261187,
    148793, 172267, 205677, 37890, 260616, 182083, 248053, 237331, 169878, 146361]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [23958, 22285, 97476, 59438, 76865, 17278, 167201, 28441, 170027, 22798, 155311, 7740, 7498,
    31467, 60748, 50882, 16912, 43424, 188661, 50998, 65360, 18398, 7911, 213254, 61541, 219206,
    9989, 11319, 142021, 59350, 28566, 18897, 69009, 50856, 43488, 119684, 60009, 89682, 31966,
    79628, 69155, 207391, 61443, 247735, 80919, 73400, 221365, 120122, 100854, 203167, 9582,
    103253, 13065, 106110]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [167109, 23958, 136247, 59438, 76865, 44271, 97476, 17278, 299, 91513, 170021, 7492, 50410,
    155311, 180709, 90880, 134150, 22798, 16912, 7740, 188661, 235463, 65360, 24107, 18398, 25746,
    213254, 9989, 79736, 53689, 206890, 128889, 25424, 7792, 69011, 50848, 96127, 7214, 60009,
    89682, 22857, 25737, 192244, 31966, 164368, 66084, 207391, 61443, 2920, 204007, 73553, 89901,
    66878, 86544, 235547, 119748, 86743, 20213, 100854, 203167, 188041, 90229, 13065, 171226,
    110254, 152932, 181419, 56512]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [22235, 22285, 97476, 22291, 167201, 179039, 44233, 170027, 50505, 180709, 7498, 159078, 127133,
    24101, 31467, 31429, 127396, 235463, 16912, 31276, 43424, 229782, 80919, 219206, 66878, 86544,
    11319, 142021, 206890, 7762, 975, 91832, 50998, 167227, 192244, 31966, 69155, 155464, 51960,
    141361, 32213, 78787, 170475, 40685, 52621, 52666, 89901, 221365, 235547, 159833, 145708,
    13678, 152932, 258671, 171637, 156517, 181941, 214059, 238221, 248079, 161986]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 167109, 22235, 170027, 179039, 59438, 22291, 159078, 31429, 180709, 63888, 167201, 43424,
    31467, 159570, 91714, 127396, 235463, 22372, 59350, 45260, 113175, 70914, 167227, 201849,
    206890, 44233, 50505, 167256, 975, 18398, 89682, 25737, 164368, 51960, 2008, 184949, 159833,
    142021, 171226, 261157, 133693, 248079]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [70280, 59110, 22235, 22285, 30850, 66, 60, 44115, 167129, 101924, 22291, 33567, 84, 64973,
    184559, 50505, 172727, 44348, 179039, 17071, 42003, 6999, 31429, 173675, 188735, 38506,
    170027, 65787, 127133, 180709, 146650, 44395, 78206, 16976, 22401, 189680, 78283, 208757, 418,
    24101, 25361, 189095, 81405, 59350, 40984, 31467, 50937, 63815, 68078, 33635, 43424, 19574,
    17440, 31786, 7506, 18218, 8268, 72896, 63888, 184234, 1129, 60757, 988, 156355, 71054, 17472,
    51076, 107197, 178399, 31495, 1205, 112341, 7539, 229782, 120666, 73125, 118440, 96107, 59957,
    176642, 51889, 51099, 95888, 7762, 17980, 18325, 97548, 59685, 60295, 125160, 50998, 8148,
    69172, 17607, 43604, 184893, 80919, 18200, 43443, 38570, 1156, 975, 167326, 25894, 60062,
    188654, 18927, 208781, 38742, 69155, 164399, 159010, 225212, 125510, 121258, 9245, 32213,
    127587, 170475, 174269, 184798, 145657, 52621, 221365, 189615, 11031, 113909, 165037, 185160,
    134768, 32578, 42482, 79029, 87931, 120114, 185189, 88139, 44943, 50875, 137822, 126837,
    79628, 1817, 176776, 41092, 169541, 201123, 162964, 229708, 189894, 86414, 127771, 147440,
    102693, 147574, 9091, 45648, 167907, 28913, 127811, 92000, 162945, 73231, 78787, 60500,
    184750, 128935, 42210, 81552, 89825, 156623, 176408, 200109, 117835, 211261, 3058, 212490,
    46891, 174550, 26685, 64482, 73631, 74252, 71279, 215860, 73913, 47119, 115578, 167386, 26793,
    74308, 231876, 147964, 43969, 194114, 125744, 159833, 127690, 224411, 61202, 180927, 142021,
    254708, 244932, 261612, 197636, 198120, 138634, 39337, 156474, 122505, 185678, 157752, 128126,
    83290, 20792, 221591, 260392, 258284, 55767, 218809, 118916, 239386, 43007, 225262, 158145,
    259629, 64806, 259200, 171637, 156517, 189449, 198616, 255760, 220793, 95254, 214059, 148869,
    261782, 261795, 257432, 111866, 182083, 146279, 38118, 248079, 161986, 91288, 222028]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22219, 187301, 33528, 78308, 97476, 39787, 44377, 44460, 22697, 169966, 50290, 158495, 198057,
    141695, 163997, 25182, 180205, 29593, 40272, 40542, 45049, 45221, 17629, 50882, 34355, 175828,
    51177, 87730, 121830, 66878, 207439, 86137, 33590, 167257, 31507, 1354, 192250, 175865, 81694,
    170422, 52432, 84847, 159000, 207206, 167998, 129978, 41418, 2424, 218394, 10501, 205826,
    224314, 165221, 242056, 142678, 13102, 13678, 179816, 233519, 148793]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22219, 169376, 187301, 33528, 67956, 97476, 78308, 59176, 150462, 50290, 193209, 169966, 31276,
    17342, 141695, 84383, 44441, 167854, 70345, 34355, 33590, 17030, 40542, 68424, 1354, 70914,
    176599, 180205, 31523, 169903, 66878, 28931, 40330, 17727, 167257, 86474, 7258, 136067, 8064,
    175865, 170422, 52432, 216106, 19056, 45552, 40685, 250996, 89901, 129978, 89952, 35789,
    100506, 99610, 66962, 101826, 125817, 234881, 243889, 13678, 137089, 200403, 148793, 95092,
    37890, 182167]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [169376, 97476, 163997, 39787, 50430, 31196, 59176, 44460, 22697, 102076, 44377, 7072, 91832,
    158495, 7185, 45221, 17629, 198057, 29593, 87730, 174671, 61645, 40272, 28931, 18016, 40542,
    167257, 45049, 159570, 175828, 51177, 81694, 184855, 39905, 200917, 66962, 73957, 146993,
    207439, 52998, 6932, 86137, 86055, 69009, 45142, 164141, 70914, 192250, 184717, 145466,
    155448, 170422, 29955, 121830, 141868, 84872, 207206, 40685, 9319, 167998, 250996, 129978,
    142373, 3229, 31382, 101826, 61993, 71298, 218394, 125817, 12167, 142511, 224306, 13102,
    156831, 233519, 200431, 186256, 148793, 133485, 37890]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [187301, 169376, 33528, 176245, 67956, 59176, 150462, 44460, 50430, 44233, 193209, 17342, 84366,
    84383, 34355, 17030, 70914, 174671, 41107, 68424, 45049, 7185, 17629, 91832, 45142, 65177,
    159570, 155416, 89952, 86137, 33590, 28931, 167256, 38892, 86474, 45221, 164141, 25443, 7258,
    65360, 184717, 145466, 175865, 81694, 184855, 164299, 151134, 29955, 52432, 102357, 121830,
    19115, 127577, 45552, 40685, 9319, 51625, 33793, 250996, 89901, 2339, 69544, 53854, 66962,
    146993, 101826, 231782, 156804, 71298, 125817, 112402, 12167, 205826, 229524, 99780, 231443,
    237526, 95092, 205677, 105184, 37890]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [70282, 59118, 169376, 67956, 22235, 39793, 33528, 167109, 30850, 66, 22372, 24001, 64973,
    22291, 176245, 16976, 180709, 42001, 179039, 38506, 146650, 188735, 31429, 59176, 22401,
    140240, 150462, 188282, 44233, 17071, 63970, 173675, 17342, 17030, 31467, 426, 95951, 84383,
    50505, 70914, 33590, 33635, 7506, 43424, 163678, 176599, 84366, 17472, 184234, 178399, 167256,
    40940, 167854, 63888, 34478, 81163, 68424, 64125, 91645, 164270, 60757, 28056, 51099, 42234,
    7539, 156355, 167858, 159570, 235463, 229782, 136067, 91815, 8148, 17910, 975, 60062, 988,
    97548, 59685, 65360, 187767, 43604, 46457, 127587, 9319, 82304, 18200, 28931, 44943, 17980,
    65846, 38892, 924, 86474, 112341, 91832, 18927, 25443, 7258, 29511, 38742, 66670, 169541,
    87680, 60786, 119991, 129827, 216106, 2008, 121209, 169903, 141361, 42591, 162945, 108551,
    9245, 170475, 18630, 128945, 66878, 11031, 89952, 115422, 150061, 47521, 82348, 61869, 35840,
    185188, 91462, 180927, 206890, 147839, 40330, 1156, 22923, 7762, 30971, 120713, 175865, 79628,
    176642, 114336, 41092, 18472, 121121, 193079, 51960, 127771, 102693, 52432, 102357, 28913,
    125510, 227429, 125661, 61065, 235506, 66836, 167971, 89901, 189615, 47432, 86544, 197608,
    243794, 213170, 69544, 136887, 114545, 99610, 96709, 200917, 173077, 101826, 90046, 183345,
    19417, 31048, 156804, 159833, 163789, 71298, 125817, 130101, 175972, 60641, 112412, 18799,
    142021, 89940, 121611, 12167, 243287, 197636, 130524, 247771, 12513, 177122, 243889, 250940,
    219520, 229524, 99780, 64740, 250528, 47929, 118916, 242732, 106588, 259663, 158145, 247157,
    226090, 205677, 199837, 105184, 105260, 238221, 248079, 251827, 161986, 182167]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [187301, 60, 44115, 59215, 101924, 170027, 50290, 24101, 127133, 189680, 31976, 172727, 120608,
    50875, 51076, 170053, 1354, 125160, 141695, 107197, 52192, 31276, 63815, 40542, 1129, 17440,
    115347, 194473, 184893, 167907, 192312, 225212, 32213, 203762, 86423, 40685, 156623, 80919,
    52621, 129978, 221365, 68868, 35789, 125744, 212417, 256336, 13262, 13678, 218809, 137089,
    49602]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 187301, 59201, 50290, 159078, 101924, 120608, 51076, 107197, 18897, 200869, 113175, 1354,
    141695, 7811, 452, 170053, 174491, 34581, 1129, 160022, 77121, 25737, 129496, 115347, 194473,
    169070, 40669, 46222, 68868, 35789, 99628, 185047, 256338, 109889, 142649, 13262, 218809,
    201821, 49602]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [187301, 60, 63763, 127133, 189680, 89671, 44348, 24101, 208757, 44395, 25361, 50430, 51072,
    107197, 81041, 52192, 452, 167784, 44975, 113175, 125160, 7811, 51177, 174671, 31495, 1129,
    50875, 65177, 77121, 141695, 184717, 184855, 34695, 164299, 125246, 71410, 184893, 225212,
    169070, 19115, 32111, 32213, 155416, 203762, 86423, 40685, 174269, 156623, 51625, 80919,
    52621, 241518, 222410, 53854, 88139, 125744, 229289, 121548, 218809, 230747, 14230, 64802,
    91231]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 63763, 17104, 24101, 208757, 44348, 25361, 127133, 452, 159078, 120608, 164237, 51076,
    50430, 167784, 1354, 141695, 7811, 51177, 25737, 184855, 50538, 34581, 1129, 113175, 77121,
    201123, 34695, 121164, 136804, 125246, 184893, 167907, 225212, 169070, 155416, 203762, 86423,
    40669, 51625, 46222, 146955, 10134, 99628, 229289, 185047, 86836, 109889, 218809, 91231,
    238411]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo2.R04.PosZ
