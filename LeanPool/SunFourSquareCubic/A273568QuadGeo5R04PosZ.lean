/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R04.PosZ
/-- Packed bitset 0 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask0 : Nat := sunMask% [
  "64fff454f4df55f7f54ff44f74f4c4ffffff4cff6456f44444f4f4f4f6f444f4467ff66effffff45f46644",
  "fc64ccffcfffffffc5f44f6cf445ffffffcccfcfd4f5df55575f55e47f4e44cfffffff4c446feefccf4444",
  "ffc665ffc4544f7ff66fffffff4544eff44ccfcecfffcccccfd5555f4c644f67f44f555fff7fffff555f5f",
  "75ff5f555fdfffffff5d5fff57ff5fffffffdfdffff55f5f7f7fffffffff555fff555f5fdddfdfd55f5fd5",
  "5f5f5f7f5f77ff5fff4ff775fdf4ffffff75edff75fffcffffff7d4df47ffdf4754df4ffffff754df47fef",
  "feffffff754df6fdfdfcfdcffdf76ff6fdfdfcffffff77fdfcffffff54f4d655575767e66f444fc6ffffff",
  "6ee7665ff5576c54f6ccccfe444446effeefffffff55f466465d46cccfcfc444c6c5544e5dfff7ffffffcd",
  "dfccffffffffd757c5f4ffc474c4ffffffec5464c6ff45d55ff5c554f6f45444g12/c55466cc5c44eeffef",
  "c4f4c4c75444cc74f5e6f46c644f44ffffff75575565e44f644fd4ffffff6cf46466f4446444f4e444f46d",
  "5444efeeeeffffff6f4ff6755df5eccfefe45444e564466c645fffffff64ffc474f5f47557556df54feecd",
  "dg13/6ff5446645fce445ff6c6f447f7f7fffffffe54f66644d44efcfcdffffffe56544ec675566f55cecc",
  "fcefcfcdffddfdfffedcfecccceffffffeccceeffffffecccfeececfeefceefefeefeffffffedcceefcccc",
  "efddfdffdfeceedccdeffecffeeffce645f6f54f4d475775d45f44g13/ecdcec47f4f44454f4d555f545f4",
  "ccff766effffffcddeee445e44ccffdde45454c554444c754576f44cccffccddfcdcdddfddcdeccfcccccc",
  "ffffffcccceccefcccdddffddfdffdffffffefeeeeffffffcdfcefddddddcccfcdccececddcccddffdddef",
  "fccc4f4f745ff4f47f57f54fe46g13/cfcefc4ffcf44f44ffcf44f44f4464ff666effffff4f44664ffc64c",
  "fefedcf4464cfccecg12/4f4ff45ffff4ffffff6ff44f4fc6c4ffffff4f446f4fffc44f4cf4cf44f4dfccc",
  "c6f666effffffcf64664f6c4ccffffdffffffcf4c4fffffff6ff64cf75f55fffcdcf75f55f7ec4ff64dc4f",
  "ffffffe5c74f6fe66f66ef6f6cdf4f64c44ff6f6ffffffff7eef6f64c44fecfcdf64c44f76d44fe6f45fef",
  "c4dfffffff4f4d6f55757f5e44ff6f6e6fffffffc446ffefecef544f6f444f6f44446ff7f6eg13/44c56fc",
  "cfcff5c44ff54447fc6c47f6f44f4fcfc55cf4dd5557d555f5dfc444cdg13/6f4c544f4f5c444f544f4e56",
  "ff6effffffff545e744fcf5cccfcdc444d5cdcccdcceccdf6f6ef444f44fffffffd5f5545e44f676ef6fff",
  "fff6e666656f4644444f4c46ff444f4447f666effffff4544f64f4c46ffffffcc4444ffffff4c664576f4f",
  "c55ff5d55ffdd555f5dffffff555ffdffffff5f5f7d57ff5d755fffdd5ffd555f5d7f7f7fffffff5f5f7f5",
  "55f5ddddfddd55f5dd55ffd5d7f5d77ff7f444ff4fcf4f4d55ff745e4ff6666f6ffffff5c44fc47f4f4444",
  "4fcc446f4f444f46f66feffffff5544f6ccfcfceeefffc445f4c554f44d64f566f4fc4f4fcfffffffffdfd",
  "d45ec4f555fd5ffffff6e66665ff7554ffcf4ef44f44445cc6f666effffff5d44ef555d55fddfdddcececd",
  "54f446e666766f64cg240/ef4f45ffffd4ff7f5fefe44fff55f5ffffffef4464eff446ef5ff4ef44f4ff44",
  "44effe6fffffffef4467ef6e76ffefcdffddddef44f4efef45eff4cf55df5f55f5dffddfdd57f55f55ddd5",
  "ffffff5dd77557f5f555d7f7d5d5ff55d5577fff7fffffff55d577ddfdddffffffd7f555f7f777ddf55577",
  "f55d"]

/-- Packed bitset 1 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask1 : Nat := sunMask% [
  "44fff454f4df55f7f54ff44f54f4c4ffffff4cff6456f44444f4f4f4f6f444f4467ff66effffff45f46644",
  "fc64ccffcfffffffc5f44f4cf445ffffffcccfcf54f5df55575f55e47f4444cfffffff4c446fcefccf4444",
  "ffc445ff44544f7ff66fffffff45446ff44c4fcccfffcccccfd5555f4c644f67f44f555fff77ffff555f5f",
  "55ff5f555fdfffffff5d5fff57ff5fffffffdf5ffff55f5f7f7fffffffff555fff555f5fdddfdfd55f5fd5",
  "5f5f5d7f5f77ff5ff54ff775fdf4ffffff75edff75fff4ffffff7d4df477fdf4754df4ffffff754df47f6f",
  "feffffff754df6fdfdfcfdcffdf76ff6fdfdfcffffff77fdfcffffff54f4d655575767e66f444fc6ffffff",
  "6e67665ff5574454f6ccccfe444446effeefffffff55f466445d46cccfcfc44446c554465dfff7ffffffcd",
  "dfccffffffdf5757c5f4ffc454c4ffffffcc5464c6ff45d55ff5c554f6f45444g12/c55466c45c44eeffef",
  "c4f444c55444cc74f5e6f46c644f44ffffff75575565e44f644fd4ffffff6cf46466f4446444f4e444f465",
  "5444efeeeeffffff6f4ff6755df5eccfefe45444e564466c645fffffff64ff4474f5f475575565f54feccd",
  "dg13/6ff5446445f4e445ff644f447f7f7fffffff654f66644d44efcfcdffffffe565446c675566f55cecc",
  "fcefcfcdffddfdffdedcfecccceffffffeccceeffffffecccfeecccfeefceefefeefeffffffedcceefcccc",
  "efddfdffdfeceedccdeffecffeeffce445f6f54f4d455575545f44g13/ccdcec47f4f44454f4d555f545f4",
  "44ff766effffffcddeee445e44ccffddc45454c554444c754576f44cccffccddfcdcdddfddcdeccfcccccc",
  "ffffffcccceccefcccdddffddddffdffffffefeeeeffffffcdfcefddddddcccfcdccccecddcccdddfdddef",
  "fccc4f4f745ff4f45f57754fe46g13/cfcefc4ff4f44f44ffcf44f44f4464ff666effffff4f44664ffc64c",
  "fcfedcf4464cfccecg12/4f4ff45ffff4ffffff4ff44f4f46c4ffffff4f446f4fff444f44f4cf44f4dfccc",
  "c6f666effffff4f44664f4c44cffffdffffffcf444fffffff6ff64cf75f55fffcd4f75f55f7ec4ff64dc4f",
  "ffffffe5c74f6fe66f66ef6f64df4f64c44ff6f6ffffffff76ef6f64c44fecfcdf64c44f76d44fe6f45f6f",
  "c4dfffffff4f4d6f55757f5e44ff6f6e6fffffffc446ffefecef544f6f444f6f44446ff7f6eg13/44c56fc",
  "cfcff5444ff54447fc6447f6f44f4f4fc554f4d55557d555f5df4444c5g13/6f4c544f4f5c444f544f4e56",
  "ff6effffffff545e744fcf5cccfcdc444d5cdcccdcceccdf6f6ef444f44fffffff55f5545e44f6766f6fff",
  "fff6e666656f4644444f4c44ff444f4447f666effffff4544f64f4c46ffffffc44444ffffff4c664576f4f",
  "c55ff5d55ffdd555f5dffffff555ffdffffff5f5f7d57ff5d555fffd55ffd555f5d7f7f7fffffff555f7f5",
  "55f5ddddfddd55f5dd55ffd5d7f5d77ff7f444ff4f4f4f4555ff745e4ff6666f6ffffff5c44f447f4f4444",
  "4f4c446f4f444f46f66feffffff5544f6ccfcfceeefffc445f4c554f44d64f566f4fc4f4f4ffffffffddfd",
  "d45e44f555fd5ffffff6e66665ff7554ff4f4cf44f44445446f666effffff55446f555d55dddfdddcececd",
  "54f446e666766f64cg240/ef4f45ffffd4ff575fefe44fff55f5ffffffef4464eff446ef5ff4ef44f4ff44",
  "44eff66fffffffef4467ef6e76ffcfcdffddddef44f4ef6f45eff44f55df5f55f5dffddfdd55f55f55d5d5",
  "ffffff5dd77557f5f555d7f7d5d5ff55d5577fff7fffffff55d577ddddddffffffd5f555f7f7775df55577",
  "f55d"]

/-- Packed bitset 2 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask2 : Nat := sunMask% [
  "g15/7f7g27/7f7g11/7fffffffff7g35/7fffff7g32/7g13/efffffffffefefffffffffefffff7g11/7fef",
  "ffffffffefeg15/efffff7g130/7fffdg10/efff7g13/eg11/effeg11/eg12/7ffdg35/dfeg125/effffff",
  "fff7f7fffffffff7f7fffffffff7fffffff7fffff7g11/eg39/7feg11/e6ffff6g30/7fffff7ffffefffff",
  "feffffeffffffefeffeg20/efffffffffefeff6efeg14/5fffffffff7f5g33/7fdg41/dfffffffff7f7fff",
  "7fffff7ffeffffeg14/eg27/effffeeffffeefffffeg35/effffeg12/7fffffdffffffff7g26/5ff5ffffd",
  "fffffffffcffffffff7g20/cg26/dffcffffefffffedfdfffffeg17/efffffffffdfdffffffffdg21/dg32",
  "/efffffcffffcdffdfdffdffdffeg21/dffdfccfcg17/effeffffffffcdg13/dffffffefeffeg12/4ffffc",
  "dffffcg17/7g12/dffffcdfcffccffff4dffffe6feffeffffffdg35/6ffffcg11/cffdfffffeg26/7ffeff",
  "7ffffffffddffffeg11/eg11/eg24/dfdfffffffffdfeffd7f7ffeffffff7f7g20/cdfffffff6g11/eg33/",
  "7f7fffdfffff5ffefffffdffdfffffff7fffffffff7g17/5ffdff5f7ffffffefffffeg13/ddg26/cffdfff",
  "fffffeffffeffffffffdfffffeg17/effffffffefffdffeffffffffdffffeffeffffffffcdg26/efefffff",
  "fdfefffffdg11/dg29/dg11/dg35/dg158/dfffffeg27/cffffcfffffcffdffeefeffeffffffffcg14/dg1",
  "8/effffeg251/dg27/7fffff5ffffdffdg41/dfffffffff7g11/5ff5fffffdfffffffdg14/7g12/7ffffff",
  "ff7f7dfffffdfddg16/dg24/7f7fff5ff7ff5fd"]

/-- Packed bitset 3 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask3 : Nat := sunMask% [
  "g413/eg65/eg125/eg41/7fffff7g65/eeffffeg30/7fffff7ffffeg54/efeffeg17/5fffffffff7f5g87/",
  "7f7fff7fffff7ffeffffeg14/eg27/effffeeffffeefffffeg35/effffeg54/5g17/dg29/dg29/effffeg1",
  "4/eg17/eg11/dffffffffdg60/cffffcffffffffdffdffeg21/dffffdcfcg17/effeffffffffcdg38/cfff",
  "fcg36/dffffcdfcffccffff6dg17/dg35/6ffffcg14/dfffffeg26/7ffeff7g14/eg11/eg11/eg42/7f7g3",
  "2/effffffff6g11/eg33/7f7g12/eg16/7g30/dffff7ffffffefffffeg13/dg39/effffeg45/dffeg16/ef",
  "ffffffffdg37/efffffdg11/dg29/dg11/dg194/dg33/cffffcfffffcffdfffefeffeffffffffcg33/efff",
  "feg279/7fffff5ffffdffdg63/7ffdg13/dg36/7f7dg65/"]

/-- Packed bitset 4 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask4 : Nat := sunMask% [
  "g158/efffffffffefefffffffffefffff7g11/7g214/eg65/eg125/eg41/7fffff7g51/7g13/e7g35/7fff",
  "ff7ffffeg11/eg32/eg11/effeg17/5fffffffff7f7g33/7fdg41/dfffffffff7f7fff7g13/eg42/effffe",
  "effffeefffffeg35/effffeg12/7fffffdg38/5g14/dffffffff7g20/dg34/eg44/dffffffffdg65/cffff",
  "fdffdffdg27/dfcefcg17/effeffffffffcg14/dg24/7ffffcfffffcg35/cffcffceffffcffffff7g52/cg",
  "11/cffdg32/7ffeff7g26/eg11/eg38/efff7f7g32/cffffffff6g11/eg33/7f7fffdfffff7ffffffffdff",
  "dg35/5ffdff7ffffffffefffffeg107/eg16/eg47/efffffdg11/dg29/dg11/dg194/dg33/cffffcfffffc",
  "ffdfffefeffeffffffffcg14/dg18/effffeg251/dg27/7fffff5ffffdffdg41/dfffffffff7g11/7ff5g1",
  "3/dg36/7f7dfffffdfdg42/7f7fff5fffff7fd"]

/-- Packed bitset 5 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask5 : Nat := sunMask% [
  "g380/eg57/7ffdg35/dg127/eg11/7fffffffff7f7g17/7fffff7g11/eg39/7feg11/eg36/7fffff7ffffe",
  "ffffffeffffeffffffeffffeg30/efeff6eg16/5fffffffff7f7g87/7f7fff7g13/eg14/eg27/effffeeff",
  "ffeeg101/5fffffffdfffffffffcg29/eg34/eg14/eg29/dffffffffdg60/dg19/eg21/dffdffcfdg20/ef",
  "ffffffffdg38/dffffcg23/7g12/dffffcdfdffecffff6dffffeg12/dg35/6ffffcg20/eg41/dg29/eg42/",
  "7f7fffffffff7f7g29/6g11/eg33/7f7g29/7g30/dffff7ffffffefffffeg41/eg62/dffeg16/effffffff",
  "fdg26/effffffffdfffffffdg41/dg11/dg228/cffffefffffcffdffefffffeg47/eg285/dffffdg69/dg2",
  "8/7g23/7dfffffdg50/7ff7ff5ff"]

/-- Packed bitset 6 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask6 : Nat := sunMask% [
  "g15/7f7g27/7g13/7g45/7fffff7g32/7g23/eg17/7g11/7g35/7g370/eg11/7fffffffff7f7g17/7fffff",
  "7g51/7feg11/eg42/7g11/effffeg32/efffffffffefeff6ffeg14/5fffffffff7f7g33/7fdg41/dffffff",
  "fff7f7fff7fffff7fffffffeg42/effffeeffffeffffffeg95/5fffffffdg39/dg34/eg44/dffffffffdg6",
  "0/dffffcffffffffdffdg27/dffcfdg17/effeg23/dffffffefeffeg17/cg23/7g17/cffdffceffff6ffff",
  "ff6feffeg42/6ffffcg14/dg32/7fffff7g38/eg26/dg15/7f7fffffffff7f7g29/6g11/eg33/7f7ffffff",
  "fff7g29/7g17/5ffdff5g14/eg44/dg13/effffffffdg36/dffeg13/effeg65/dg29/dg11/dg35/dg158/d",
  "g33/cffffcfffffcffffffffeffeg23/dg23/eg279/7fffff5ffffdffdg41/dfffffffff7g14/dg28/7g12",
  "/7ffffffff7f7dg50/7f7fff5ff7ff7fd"]

/-- Packed bitset 7 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask7 : Nat := sunMask% [
  "fffffcfffddffff7f5g22/76fff5dfeffdfdfffff6eff7g14/eg15/dfffffffeff77ffff55g19/7ff7g20/",
  "7fe7ffeg17/eff7ff7ff7ffffffff6g26/7ffffffff6ff7g133/dg29/7fffffdfffff7g26/dg11/dffdg23",
  "/dg11/edfdff7g20/e776dff5d7g14/eg20/6ffffffdfcfdg10/77g18/effffffffd7g24/7efffff7ffdff",
  "7fffff7fff7g16/dff6g21/77g12/c7fff77g36/7g16/77g46/7g16/d5fffffffff7f7g27/dd5fff5fdg10",
  "/dg15/dff7ffffffffdffdfffffffff7f7fff7dffff7ddfffffeg32/effeffffffeffffeefffffefefffef",
  "fffeffffffefeffeg18/efeffeg12/7fff7fdfffddfff7fdg27/dfdg12/5fffdffff7g20/dfffddg22/5ff",
  "ffffeg35/efffffeffdffdfffffdg60/5fff7cdffdfd7fd7g26/6ffffccfc5ffffffff4fc7ffffe77effff",
  "ff4fcfffffffffeffffdg24/7ffff4fffffcg24/7fefffefffdcffcffceffffcffefdf6feffeg11/6g11/d",
  "ffffffefeg13/dcffffdfffffdcffdffdg23/7fffff7ffeff7fffffdg20/eff6ffffffffcfdg12/7ffefdg",
  "18/efff7f7g28/deffc5f6fffff6g10/7eg20/cg12/7f7fffd5ffff7ffffffffdffdffdff7g29/5ffdff5g",
  "11/7ffeff7g32/effffffffdfffff7g16/dg23/effedffdfefffdffeffffeffffdfffeffeffffffefcffeg",
  "41/ddfffff5ffffdg18/7fffff5fffddffffffdffffd5fffdg13/dg33/df7g125/dfffdfffffffffdffdg3",
  "0/cffffcfffffcffdfdfefeffeffffffffcg11/dfddffffffffeffeffffffefffdeg245/dffffdeg26/e77",
  "6eff5d6efdff5effff4ffd7dg27/efddffffffefe7f6ffffffeff7df5fff5fdfffdfffdffdg24/7ff7f7ff",
  "f7f7dfffff5fd7dfffff7fffffff5fdff7g21/777fff55f7ff7fd"]

/-- Packed bitset 8 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask8 : Nat := sunMask% [
  "fffffdffffdffff7f5g22/7ffff5dffffffdfffff7fff7g41/77ffff55g45/e7ffeg17/eff7ff7ff7fffff",
  "fff6g35/eg256/efffff7g20/e77ffff7f7g14/eg29/eg12/7g29/7g31/7fffff7g51/7g13/e7fff77g36/",
  "7g17/7g46/7g16/d5fffffffff7f7g33/7g12/dg30/dfffffffff7f7fff7dfffffddfffffeg42/effffeef",
  "ffffefefffeg11/efeg21/effffeg12/7fff7fdfffdffff7g44/5fffdg25/dg27/5ffffffeg44/dfffffff",
  "fdg60/7fff7cfffdfdffd7g26/6ffffcefcfffffffff6fcfffffe77effffff6fcg14/dg24/7ffffcfffffc",
  "g24/7fefffefffdcffcffceffffcffffdf7g51/dcffffdfffffddffdg32/7ffeff7g26/eg11/eg17/efdg1",
  "8/efff7f7g28/deffcffffffff6g10/7eg33/7f7fffd5ffff7ffffffffdffdfffff7g29/5ffdff7g50/eff",
  "ffffffdg22/dg23/effffffffeg16/dfffeffeffffffefcg45/dfffffdffffdg18/7fffff5ffffdffffffd",
  "ffffd5g179/dfffdfffffffffdg33/cffffcfffffcffdfdfefeffeffffffffcg14/dg18/efffdeg250/dg2",
  "8/77ffff5dfffdffdfffffffff7g31/dfffffffff7g11/7df5fffffdfffdfffdg30/7f7fff7f7dfffff5fd",
  "7dfffff7fffffff5fdg24/7f7fff55ffff7ff"]

/-- Packed bitset 9 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask9 : Nat := sunMask% [
  "fffffdfffffffff7f5g27/dfffffffdg48/eff7fffff5g46/eg27/7ff7ffffffffeg35/eff7g253/edfdff",
  "7g20/efffdffdf7g87/7g31/7fffff7g51/7g14/7ffff7g36/7g64/7g17/5fffffffff7f7g33/7g43/dfff",
  "ffffff7f7fff7g13/eg42/effffeeg11/effffeffffffefeg21/efeg140/eg41/effdffffffffdg60/7fff",
  "fcfffffdffd7g26/6ffffcefcg18/7feffffffefcg14/dg24/7ffff5fffffcg24/7fefffeffffcffcffcef",
  "fffcffffff7g28/dffffffeg28/dfffffdg29/7fffff7fffffdg47/7g27/7f7g29/effcffffffff6g11/eg",
  "33/7f7fffdfffff7ffffffffdffdffdff7g29/dffdff7g17/7g32/effffffffdfffff7g16/dg27/dffdfeg",
  "20/effeffffffeg46/ddg35/5ffffdffffffdffffdg194/dffdg41/cffffffefeffeffffffffcg14/dg18/",
  "eg284/7g10/dffffffffdg35/dfffffffff7g11/7ffffffffdg35/7ffffffff7ffdg23/dg26/7fffff5fff",
  "ff7ff"]

/-- Packed bitset 10 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask10 : Nat := sunMask% [
  "g15/7f7g27/5g13/7g45/7fffff5g23/7g22/e7ffeg23/7ff7ffffffff7g26/7ffffffff7g257/dfdff7g2",
  "0/e7ffdff5f7g44/eg12/7g19/efffffffff7g31/7fffff7g51/7g13/eg42/7g64/7g17/5fffffffff7f7g",
  "33/7g43/dfffffffff7f7fff7fffff7fdfffffeg32/efffffffffeffffeeg11/eg13/eg21/effffeg12/7g",
  "14/7g29/dg23/7g20/dg34/eg53/dg60/5ffffcffffffffd7g26/6fffffefeg17/e7feffffff7fcfffffff",
  "ffeffffdg24/7ffffcg32/efffeffffdffeffeeffffcffffff6feffeg23/dg23/cg47/7fffff7g81/7f7g3",
  "2/effffffff6g11/eg33/7f7fffdfffff7g17/7g29/5fffff7g59/dfffff7g16/dg23/eg29/effefffffff",
  "fcg56/dg29/dg11/dg194/dg44/cffffffefeffeffffffffcg14/dg18/effffeg279/7fffff7g49/dfffff",
  "ffff7g11/7ff5g41/7ff7fffff7f7dg23/7g26/7f7fff5ff7ff7fd"]

/-- Packed bitset 11 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask11 : Nat := sunMask% [
  "g15/7f7g23/7fffdg59/7fffff5g20/7ff7g26/eg23/7ff7ffffffffeg35/6g166/7fffffdfffff7g26/dg",
  "50/edfdff7g20/eff6dffdf7g44/cg42/7g25/efffff7fffff7g26/dff7g21/7g56/7g64/7g17/5fffffff",
  "ff7f7g27/df5fff7g28/dff7ffffffffdffdfffffffff7f7fff7g13/eg32/effeffffffeffffeeg11/eg11",
  "/efeffeg18/efeg21/dg38/dg44/dg34/eg53/dg60/5ffffcdffffd7fd7g26/6fffffefeg18/7feffffffc",
  "fcfffffffffeg29/7ffffcfffffcg26/efffeffffdffeffeeffffcffffff6ffffeg11/6g11/dffffffeg28",
  "/dfffffdg23/7fffff7fffff7fffffdg23/7g23/7g27/7f7g32/e7f6fffff6g11/eg20/cg12/7f7fffdfff",
  "ff7ffffffffdffdfffff7g29/dfffff7g50/effffffffdfffff7g16/dg111/dg35/5ffffdffffffdffffdg",
  "54/7g139/dg44/cffffffefeffeffffffffcg11/dffdg18/eg256/eg26/e7feefffffefffffeffffcg32/e",
  "ffdffffffefe7g11/7ffffffffdg10/dg24/7ffffffff7f7dg23/dffff7g21/7f7fff5ff7ff7ff"]

/-- Packed bitset 12 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask12 : Nat := sunMask% [
  "g15/7f7g29/7fff7f7g29/7g27/7f7g126/dg23/dg17/dg11/dg35/dg17/dg31/eg29/7g27/7g35/7g19/7",
  "ff7ffffff5f5fffffffff7ff7fffffff7g12/dfdg36/5f7dff5ffdffff7g11/efffffffff7f7fffffffff7",
  "g11/6ffeffff7fffff7effeg25/6ffffffeffffffff6f7fff6f6fffffffffefeg54/efccfcfffdffeffefe",
  "ffffff7ffff7ffffffefeffffffff5ef6ff66f6eg13/4fffffffff7f7ffffffffddg19/5fff7feffcdg25/",
  "6ffffffffeffdfffffffff5f6ff67f7fffdg136/7fffeg19/dfff4ffff7ef7ffeffffffdg29/cg10/7ffff",
  "ffcfffff7g10/cg14/eg17/defffffffdffffffffdffdfffffffffefefffffffffeg17/effffeffffffffd",
  "ffffffdg14/7ffefeg21/6fffffef76ffdf5dfdfffffffff6feffffff7ffefeffffffffeffdeff4ffcfcef",
  "eg12/dffffcg12/efffffcg17/5ffffdeffffecfcff6dfdfff6ffffeffffffdffffeg35/cfffff7g14/eff",
  "fff7g20/7fffef7ffeff6ffdg18/efeffffffffeffdfffefdg17/dg14/77f7fffffffff6g10/7g11/76f6f",
  "f6ff6g11/eg27/effff66f7fffef7fff6fffffff7ffffffff77f7ffffffcf54g19/dfff7f7ff7effffffff",
  "eg14/dg19/ddfdcffcffefdfff6ffdg13/7ff7ffefff6f7effffffff7f7eff7ffff7fffff7ef6fffdffdff",
  "7ffefeffffff5ffcg26/cfeeff7ffdfdfffffdffffffff7g11/7g11/7ffffffffdffffffff7ffdg35/dfff",
  "ffdff7fffff7g147/eg28/5effef6ef4cf4ffddfffff6fefffffffffeg13/dffffffdf5fff6f66f7fffefe",
  "g254/7g11/ddg10/5dg10/7ff7fffdfffffdg19/7g11/dfffdfdff7ff7fffff5ffffffdg23/5ffdg14/7g1",
  "0/7dffdffdffdg17/dg17/5f5fffffffff7f77ff5fd"]

/-- Packed bitset 13 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask13 : Nat := sunMask% [
  "g15/7f7g29/7fffff7g57/7f7g503/7g29/7g57/eg11/eg56/eg11/effeg31/5efefffeffeg13/dfffffff",
  "ff7f7ffffffffdg20/5g44/eg12/7f7fff7g146/eg71/eg34/dg14/eg38/dg21/eg17/eg20/dg17/efeg27",
  "/eg20/eg11/eg17/cffefeeg14/dffffdg12/efffffcg17/5ffffdffffffeffff7ffffff6g52/dg62/dg72",
  "/7f7fffffffff6g23/efffffff7g39/effffe6f7fffef7g23/7ffffffeff6g19/dfff7f7g12/eg38/eg31/",
  "7ffeg15/7ffeg13/7effffffffdff7ffeffffffff7ffeg26/efffff7ffdfffffffdg41/dg11/dg239/dffd",
  "dg323/dg35/dg35/dfdg138/"]

/-- Packed bitset 14 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask14 : Nat := sunMask% [
  "g15/7f7g29/7fffff7g57/7g326/7g166/efffffffff7f7fffffffff7g11/7fffffff7fffff7g45/7f7fff",
  "7feg11/eg54/effffefffdffeffffeg18/efeffffffff5efeff6ffeg14/5fffffffff7f7ffffffffdg20/5",
  "fff7g43/dfffffffff7f7fff7g170/4ffff7g12/dg29/cg34/eg14/eg38/dg44/eg15/dg14/7ffffeg21/6",
  "fffffeg20/7feffffff7g13/effdeff5ffefeffeg17/cg36/7ffffdfffffeeffff6ffffff6ffffeg47/cff",
  "fff7g14/eg26/7fffff7ffffffffdg29/effffffffdg33/7f7fffffffff7g23/7f6fffff6g11/eg33/7f7f",
  "ffffffff7g19/7ffffffdfd5g19/dfff7f7g12/eg41/dffffffff7ffdg16/7ffefff7g11/7g16/7effffff",
  "ffdff7ffffeffffff7g29/dfffff7ffdfdg47/dg11/dg35/dg567/dg35/dg20/dg26/dg14/7g10/7dfffff",
  "dffdg35/5f5fffffffff7ff7ff5fd"]

/-- Packed bitset 15 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask15 : Nat := sunMask% [
  "g17/7g33/7f7g57/7g527/efffffff7g51/efffffef7fffffffffeg56/efefffffffffeffeg20/efefffff",
  "fffdefefff7feeg13/dfffffffff7f7g29/5ffffffffcg35/eg12/7f7ffe7g146/eg29/eg65/7g25/eg26/",
  "dffffffffdffdg39/eg20/dg47/efffffffdg24/eg10/effffffcffcfeeg14/dg17/efffffcg17/5ffffde",
  "fffffeg11/6g104/eg10/dg18/eg17/efdg32/77f7fffffffff6g10/7g14/7ff7ff7g44/e6f7g26/7ff7ff",
  "ffffeffeg25/7g12/eg35/dfdcg28/7ff7ffeg32/7ef6ffffffdfffffeffffffff7ffeg26/efefff7g43/7",
  "ffffffffdffffffff7g570/dg35/dg176/"]

/-- Packed bitset 16 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask16 : Nat := sunMask% [
  "g17/7g29/7fffff7g186/dg89/dg17/dg125/7g19/7ff7ffffff5f7fffffffff7ff7fffffff7g51/5f7dff",
  "dg31/7g21/efffffff7fffff7fffeg25/7g15/ef7fffef7fffffffffeg56/efeeffffffffeffeffffffff7",
  "ffff7ffffffefeffffffff7efeg20/dfffffffff7f7ffffffffddg19/5fff7g31/7ffffffffeffdfffffff",
  "ff5f7ffeg167/dfff6ffff7g12/dg29/cg49/eg35/dffdfffffffffeg29/effffeg15/dg19/eg21/6fffff",
  "eff6g17/7ffffffff7ffeg10/effdfff4ffcfeeg19/dg36/7ffffdffffffefefffffdfff6g104/eg29/eg1",
  "7/efdg32/77f7fffffffff7g10/7g12/7f7ff7ff7g44/e7f7fffffffff7g17/7f7ffffffdf55g19/dfff7f",
  "7ff7fffffffffeg34/ddfdcg11/6g16/7ff7ffeg21/7ffff7fffff7ef6ffffffdfffffeffffffff7ffeg28",
  "/efff7g31/7g11/7ffffffffdffffffff7g38/dfffffdg525/dg11/dg23/dg176/"]

/-- Packed bitset 17 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask17 : Nat := sunMask% [
  "f5fffdfffffff7f7f7fffdfff5fff5fffffffefff5f6fff5f6fff7f4g13/7g11/7f7f6fffffdg13/5fffdg",
  "10/dfcg11/7fffdfffff7fdg11/57ffeffffffff7ffffefffffffff7ff7ffffffff6ff7ffff4fffdfdfffc",
  "fffffdfd7ffff7fff6g130/7g18/7g16/7g11/7g12/7g11/7g35/7g18/77ff7ffffff555ff7ffffff7ee7f",
  "65ffff7fffffffefdfeg24/4e5ffffccfffcff5f6dfd5g14/dddffcfffffffff7f7ddfdffdff5f5fffffff",
  "e57f4e6fff7f7fff7dd5df6g18/eff7f6ff7fffeeffffcff5f6eff7f6dc7ffffffdfcg13/77ff7ffffff77",
  "fff7g12/7ffff7e67ff6eeeffeg18/6ffff6777fffefefffeffff6efeff6g13/cfff4ffffffff77f7fdfdf",
  "fffddg19/5fe77feg29/7fc6fffffcffdfffffffff5f6fe6ffffef5fdfeeffeg31/eeffeffffffeefffeef",
  "efffffffffefeffeffffffeffffefeeg14/eg12/eefffe745g10/777ffdffdg15/edfff47fff7fefffff77",
  "ff7fffffffff7ffffffffefffff445fffccfffffff5f7ffffffdcfffff6f7fffcfffeg13/dfdg15/ecffcg",
  "14/dffdffffffffeffeg13/ddffffcfffdfffffcffcg15/5f4ff5ffffffff77f7dg23/6fffffef77g16/e7",
  "feffffff6ff7ffcfffffcffffdcff5f4cfedfeg14/effcg18/7ff7f5ffffffff47ff6ffffdfffffeefeffe",
  "ffffff6fe7feffffffeff7f6ffffffeffffdffffffefcfffffffff6ff7fcf7fff5fffffff7fff7fffffff7",
  "fff5g11/5f6fff7f7fff7f6fffcg23/6f7fffffefffffffff4fffff7fefffffeg17/7f7f7fdfdfff7f7f7f",
  "ffffffe4g10/777f6f46df6g11/eg14/4ffffccffffffdfffff7f7ff6ffff6f5ff7feg11/77ffddffffd55",
  "5g15/6fffff7f7fff77fffffffff6g14/7g14/dff7ffcfddffdceffff6f7ff5f5ff5ffffffff7ff7ffffff",
  "7f7ff7ffffff7g10/7ff7ff7ff7ff7ffffff7g11/7ffff7g12/dffdf5ffffffdf7fff7ffdfdg13/7g10/5f",
  "5ffdffffff5f5fff57fffdffffffdd7ffdg18/7g11/dddffdfffffddfdfffdfffff77g486/4g11/7ffffff",
  "dffff55f7ffffffff47f6effff7ef7ff7effdf6g18/eff7f7ef6fffffefffffffffefe5f6ffffffeff5ff5",
  "7g22/55fdffffffff5ff7f557fffff7f7f7d5fdg20/7ff7f7ddg10/dff5f5fff7f7ddffff77f5fd"]

/-- Packed bitset 18 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask18 : Nat := sunMask% [
  "g15/7f7g65/7g21/7g53/7ffeg23/7ff7ffffffff7g26/7ffffffff7g262/7ffffffdfdg12/7ffdffff7g4",
  "4/dffffffdfffff7g19/cfffffffff7f7fffffffff5g19/7fffff7g29/6g15/5f7fff7fefffffffffdfcg1",
  "01/7fffff7g17/5fffffffff7f7ffffffffddg19/5fff7g31/7ffffffffdffdfffffffff7f7fffffffffdf",
  "ffffffeg42/effffeeg11/eg68/7g53/7g20/cffffffff7f7g15/7fffffffeg53/dg60/dffffdfffffffff",
  "7g26/6fffffeff7g17/7feffffff7g11/cffffdfff5ffefeffeg17/cg36/6ffffdfffffeeffffeffffff6f",
  "fffeg11/eg11/dg23/cfffff7g41/7fffff7g29/6g17/cg33/7f7fffffffff7g23/7f6fffff6g11/eg33/7",
  "f7fffffffff7g17/7ffffffffdfd5g23/7g14/eg32/7g17/7ffdg16/7ffffff7g11/7g10/7fffff7g12/7g",
  "11/7g22/5g12/7ffdfdg47/dg11/dg35/dfffffdg537/7g65/7g14/dg23/5ffdg14/7ffffffff7f7dg44/5",
  "f5fff7f7ffffff7ff5fd"]

/-- Packed bitset 19 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask19 : Nat := sunMask% [
  "g15/7f7g23/7g63/7g53/7ffeg23/7g38/7ffffffff6g166/7g95/7ffffffdfdff7g11/6dffff7g44/dfff",
  "fffdfeg20/dffcfffffffff7f7fffffffff5f5ffffffffdffcfffff7fffff7g45/dfefff7g38/7ffff7g12",
  "/7g64/7g17/5fffffffff7f7ffffffffddg19/5fff7g40/dffdfffffffff7f7g17/eg35/effffffeffffeg",
  "12/eg55/dg35/dg51/cffffffffdg25/eg32/dffcg17/dg11/eg23/dfffffcg18/5fdg12/7g26/6fffffef",
  "f7g17/7g20/cg34/dg18/7ffffdffffffffdfffeffffdfffffefffffeffffff6ffffeg23/dffffffeg46/5",
  "g11/7fffff7fffff7fffffcg41/cfffff7g27/7f7fffffffff7f7g23/6fffff6g11/eg20/dffffffdfffff",
  "7f7fffffffff7ff7g14/7ffffffffdff5g23/7g14/7g35/eg14/7g19/7g29/7fffff7g47/dg42/5ffffdff",
  "ffffdfffff5ffffdffffffdffffdg41/dg12/7g487/dg35/d7f6effff7effff7g48/eff7f7g36/5ffdffff",
  "ffff5ff7f57ffffffff7f7dffdg41/dfdfff7f7ffffff7ff7ff"]

/-- Packed bitset 20 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask20 : Nat := sunMask% [
  "fdg13/7f7fffffff5g21/7f6fff7g29/7g60/7g14/7ffeffffffff7ffffefffffffff7ff7g11/7g32/7g26",
  "2/7ffffff55g11/efffefffff7g43/dfffffff7f7dffdg14/ddfffcg11/7fdffffdffdfffffffffefffcff",
  "fffff7fff7dffdf6g23/6g12/dffdf6fffff6dcfffffffffeg55/eeffeg18/7ffff7ffffffefeffffffff7",
  "efeffeg13/cfff4fffffffff7f7fdffffffddg19/5fef7feg29/7ffffffffcffdfffffffff7f6feeg144/7",
  "g21/edfff6ffff7feg19/7g20/ccfffffff7f7g13/6f7fffcfffeg32/dffcg14/dffdg11/eg19/cfffdfff",
  "ffcffcg15/dg14/7g26/6fffffeff7g17/7ffffffff7ff7ffffffffcfffffcff5ffcfeg20/dg36/7ffffdf",
  "ffffeffeffeffffff6ffffeg11/eg11/dg23/ef7fff7g19/7g21/7f7fff7f7fffeg31/efffffffffcg13/e",
  "g19/7f7fffffff7f7fffffffffeg11/7fff6f7fff7g11/eg19/eg13/7f7fffffff6f7g17/7fffdffffd5d5",
  "g21/7f7fff7g10/6g14/7g17/7ffdfddfffffffff6f7g19/7g18/7g10/7fffff7g24/7g20/df5g12/7g52/",
  "dg11/dg31/dfffdfffffdg13/7g511/dg20/effff7fffdg44/effff6g12/d7g22/57fdg14/7ffffff7ffff",
  "ddfdg38/dff5fdfff7f7ddffff7ff7ff"]

/-- Packed bitset 21 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask21 : Nat := sunMask% [
  "fdg13/7f7fffdfffdg11/efff7fffff7fffffffeg35/dg13/7g40/dg12/7ffeffffffff7g14/7g47/6g258",
  "/7fff7ffffffd7g11/efffeg42/7ffffffdfffffffff6g19/ddffcfffffffff7f7fffffffff5fffffffffe",
  "f7f6fffffff7fff7fdfdf6g39/5f6fff7f7fcg34/7g23/e7fff6fefffeg24/7fffffeg10/6effff7g13/df",
  "ff5fffffffff7f7fffffffffdg19/5fff7g40/dffdfffffffff7f7g49/efffeffffffeffffeg12/effffeg",
  "49/cdg18/dg15/edg45/cfffffccfffffffdg15/efffffcfffeg35/cg17/dg11/eg19/cfffdfffffcg18/d",
  "fdg12/7g26/6fffffeff7g17/7g14/cfffffcffffffff5g25/dg18/7ff7g19/dfffffefffffeffffff6ff7",
  "feg18/effffdffffffeg18/7fff5fffffff7fff7fffffff7g15/5fffff7f7fffff7fffcg31/efffffffff5",
  "fffff7fffffffeg19/7f7fffffff7f7g21/7fff6f7fff7g11/eg19/eg13/7f7fffffff6f7g17/7ffffffff",
  "dfd5g23/7g14/7g32/7ffefffffdcfffffef7g19/7g29/7fffff7g45/df5g31/7g33/dg43/dfffdfffffdg",
  "13/7g505/dfffff5g11/7f6ffffffeffff7g48/eff7f7g36/55fdffffffff5ff7f55ffffff7f7ffd5fdg26",
  "/dg14/dfdfff7f7ddffff7ff7ff"]

/-- Packed bitset 22 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask22 : Nat := sunMask% [
  "57c4fcccccfc55d5f5dcfdfc44f4f545f4f444c6f446ccf4c5c4ff44fcg14/44c4f4ffffff66e6f6c4c5f4",
  "fffffcc4d4f544c4f4f4d5ff1080f08888fc1f91f198f8faf09ff104f4f0f88af8ca88f8c181f000f8f0ff",
  "ffff2f88f12280f0ffffff8080f32081f0fff8f81191f1ffffff4fc5g122/3bfff7dddffd11f1ff99f9fd3",
  "bb7ff31f1fd1193f713d9f5b191f511fbf5ffffff3f91f5g12/999dffbbbbfffff9fd9999fd1391f5119ff",
  "f98fff8888ffa51dff1bafffa009ff111fff1008ff00a8ff0g24/008ff0ffffff119ff3888ffffffffa519",
  "ff9119ff1108fff1fcff0afaffa1f91f19ffbf80ff1f10ffdff0f87f04ffdf48f8ff11ff9f0ffffff2f81f",
  "08f81f0ffffff4ff5f61f81f0fff9ff2fa3f30f81ff0f89ff32aaffeaaafaffffffbafafb2abff322faf2f",
  "fffff3bbbf3a7faf222fff2ffffffffbbf322aaf2ffffff22aaf363ebf2fffafe22abf3ffffffaaabfff5d",
  "5f5fffffffbb3f3fffffff991f1f1f1f1ffb3f9f3f9f1ff91g16/99f9f195f1fffffff191f3f991f1fffbf",
  "bf191f3f5d5f5f191fffaa2f2faaaffffffffbafafa3bb3f32bf2f22aaaf2bbbbffaba2f2aafaf2ffffff2",
  "fa6fa6aa6f2ffffff3aa2f23fb3f3fffbfb2aa2f36ee6f63bb3ff9888ff8f8ff8fd9df9dcfcfc8898f988f",
  "8f8a88ffdfaa8f8c988f8b8f8f8ffffffaf88fa8cf8f8ffffffc8f8facc8df8fff9f9faaaff8888f898fff",
  "ff8aef8fffffff99ff9f8fefaf99ff9f8fefaffcffcfbcef8fb8ef8fffef8ffffffffcef8f8aef8fffffff",
  "88efff88ff8fffef8fccffdfffffff8cfff1080f0988ff81191f39ff8fd0090f111f1f1ffffff2288f0878",
  "0f0g12/2fa0f20889f0ffffff44e4f600a1f0fff8ff19b1f9ffffffff81ff3fd3f1ffcaf8fffffffffbf92",
  "fd2f9aff6ff2fc2ffafcff8afcaf8affef8ffffff2ff2f06feef4ffffff2fc2f2afc3f4fffaf86fc6f52fc",
  "2f03fd3fff1f3f1fffaf8f1f3f1f8faf8f0f3f1f1f6f0f1f3f1fffef0f1f2f0f0fbf8fffffffff2f0f0f2f",
  "0fffffff5f6f6f0f3f4fffff8f1fff1f0f2f0f8f3ffff95f1888cfa19f5f1f8fcf82095f180f4f1c8aeff0",
  "2fff081c4f080fff0ffffffff96f00094f0ffffff3faff20085f4fffcfa22f6f30fc4f00085ff5cc4ffcfc",
  "cff5dd5ffdcfcffcdd4ff6ff4ff6ef6ff4eccffddd5g14/7fe6ff6feg15/4cc5fffffcff4cf5ffccc4ff4c",
  "c7fff080f0fccffff591f1fafafaf1b4f1fff0f0f082f0f2c8f0f990g16/80f0g13/180f2f0c1f0fff8f8f",
  "480f1f193f1f1f1fff180ff888ff9f193f398fffc0090f140f0f080f2f04288f48182f10ff8f0ffffffffa",
  "2fff4c4f4g12/088ff0fffff8ffa4f18f88f80281ff54c4fc889cf87ffff79ffef80096f191f5f10186f02",
  "2aef2c184f8f0fcf8ffffff2ff4f00084f0fffffff8c4f28085f0fffcf80f84f122f6f20085ff30b4f0ac8",
  "cf8f19df1b9fdf93f94f174f4f42486f066ccf4ffffff3ffff3ffffff6fc4f43197f1ffffff2184f22085f",
  "0fffcf82184f13197f32885ff91b1f188acf831b1f3b8fcf888b8f922f2f200a2f8ffffff81a0f0g12/2fa",
  "0f002a0f0g12/01b1f0fff8fa88e8f900a0f0f2a3ff32f3f6fbbbff33b3ffbefaff66f6f722f2f6a2a2f62",
  "2aaf6a3a6f622faf6ffffff2fa2f622a6f6ffffff2aa6f733b3f7fffaff2aa2f722a2f622a3ff5fc4f48fc",
  "8fafff5f19ff9ffffffff1ff1f14f82f06faaf2cf80f1g18/0f80f0ffffff0f80f20f81f0ffffff4fc4f50",
  "f80f0g12/98fbfc19f9f59af9fc00f1ff04f1f608f3f602f9fca3f3f600f9f4ffffff2ff3f622f3f6fffff",
  "f04f1f6fffffffff9fc08f1f502f1f428f5ff"]

/-- Packed bitset 23 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask23 : Nat := sunMask% [
  "57c4f4ccccfc55d5f5dcfdfc44f4f545f4f444c6f446ccf4c5c4ff44fcg14/44c4f4ffffff66e6f644c5f4",
  "fffffc44d4f544c4f4f4d5ff1080f08888f81f91f198f8faf09ff100f0f0f88af88a88f88181f000f8f0ff",
  "ffff2f80f10280f0ffffff0080f30081f0fff8f81191f1ffffff4fc5g122/33bff7dddffd11f1ff99f9fd3",
  "3b3f711f1f51193f71399f59191f511fbf5ffffff3f91f5g12/9999ffbbbbfffff9fd9999fd1391f5119ff",
  "f98fff8888ffa119ff1bafffa009ff111fff1008ff0028ff0g24/008ff0ffffff119ff3888ffffffffa119",
  "ff1119ff1108fff1f8ff0afabfa1f91f19ffbf80ff1f10ff1ff0f83f04ffdf48f8ff11ff9f0ffffff2f81f",
  "00f81f0ffffff4ff5f61f81f0fff9ff2fa3f30f81ff0f81ff32aaffaaaafaffffffbafafb22bff322faf2f",
  "fffff33bbf3a3faf222fff2ffffffffbbf322aaf2ffffff22aaf323abf2fffafa22abf3ffffffaaabfff5d",
  "5f5fffffff3b3f3fffffff191f1f1f1f1ffb3f1f3f9f1ff91g16/91f1f191f1fffffff191f3f191f1fffbf",
  "bf191f3f5d5f5f191fffaa2f2faaafbffffffbafafa3bb3f32bf2f22aa2f23bbbffaba2f22afaf2ffffff2",
  "fa2f22aa2f2ffffff3aa2f23fb3f3fffbfb2aa2f36ee6f63bb3ff9888ff8f8ff8f999f9dcfcfc8898f988f",
  "8f8888ff9faa8f88988f898f8f8ffffffaf88fa88f8f8ffffff88f8fa8889f8fff9f9faaaff8888f898fff",
  "ff8aef8fffffff99ff9f8fefaf99ff9f8fefaffcffcfb8ef8fb8ef8fffef8ffffffff8ef8f8aef8fffffff",
  "88efff88ff8fffef8fccffdfffffff88fff1080f0988ff81191f39ff8f90090f111f1f1ffffff0288f0838",
  "0f0g12/2fa0f20081f0ffffff44e4f600a1f0fff8ff11b1f1ffffffff81ff3fd3f1ffcaf8ffffffbffbf92",
  "fd2f12ff2ff2fc2ffafcff8afcaf8affaf8ffffff2ff2f06fe6f4ffffff2fc2f22fc3f0fffaf86fc6f52fc",
  "2f03fd3fff1f3f1fffaf8f1f3f1f8faf8f0f3f1f1f2f0f1f3f1fffaf0f1f2f0f0fbf0fffffffff2f0f0f2f",
  "0fffffff5f6f6f0f3f0fffff8f1fff1f0f2f0f0f3ffff95f1888cfa11f5f1f8fcf80095f100f4f188aeff0",
  "2fff08184f000fff0ffffffff96f00094f0ffffff1faff20085f0fffcfa22f6f30f84f00085ff5cc4ffcfc",
  "cff5dd5ffdcfcff4dd4ff4ff4ff6ef6ff4eccffddd5g14/7fe6ff6feg15/4cc5fffffcff4cf5ff4cc4ff4c",
  "c7fff080f0fccffff191f1fafafaf1b0f1fff0f0f082f0f288f0f190g16/80f0g13/180f2f081f0fff8f8f",
  "080f1f193f1f1f1fff180ff888ff9f193f398fff80090f100f0f000f2f00288f08182f10ff8f0ffffffffa",
  "2fff4c4f4g12/008ff0fffff8ffa0f18f88f80281ff54c4f4889cf87ff7f79ffef80096f111f5f10186f02",
  "2aef28184f0f0fcf0ffffff2ff4f00084f0fffffff084f20085f0fffcf80f84f122f6f20085ff30b4f0a88",
  "cf8f195f1b9fdf93f94f174f4f42086f066ccf4ffffff3ffff3ffffff6fc4f43197f1ffffff2184f22085f",
  "0fffcf82184f13197f32085ff11b1f188a8f811b1f398f8f888b8f922f2f200a2f0ffffff81a0f0g12/2fa",
  "0f002a0f0g12/01b1f0fff8fa88a8f900a0f0f2a3ff32f3f6bbbbff33b3f7bafaff66f6f722f2f622a2f62",
  "2aaf6a3a2f622faf6ffffff2fa2f622a2f6ffffff22a2f733b3f7fffaff22a2f722a2f622a3ff5fc4f48f8",
  "8fafff1f19ff9ffffffff1ff1f10f82f02faaf28f80f1g18/0f80f0ffffff0f80f20f81f0ffffff4fc4f50",
  "f80f0g12/98fbfc11f1f59af9fc00f1ff00f1f600f3f602f9f4a3f3f600f9f4ffffff2ff3f622f3f6fffff",
  "f00f1f6fffffffff9fc00f1f502f1f420f1ff"]

/-- Packed bitset 24 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask24 : Nat := sunMask% [
  "7ffffcfffdff77f7f5fdfdg14/7feff677fdffffefff75g35/dfffdffffffeff7fff5g21/efff7f7g17/6f",
  "feffefffffff7e7f6f7fff6ffffffffeg36/7f7fffffffff7g143/dg17/7f7fffdfdfffff7g15/7g15/dg4",
  "0/dffffed5dg23/eff6dffff7g36/dddffffccg29/dff5fffffeffd7g22/effefffff7fffff7fffdf7g45/",
  "7ffffe5ffffffff7g34/7ffffff7ffff7f7fff777g46/7ffff7g17/5fffffffff7f7g17/7fffffffffdf5f",
  "ff7g33/ddffffddffdfffffffff7f7fdf5g13/eg30/efeffeffffffefeffeeffffeffffffffeffeg30/efe",
  "g140/eg13/dg15/eg17/efffffcg25/dg29/effff7fdff4fffffd7fd7f7g17/7g12/efeff6g14/e7feg23/",
  "dg21/7ff7ffff5fffffcg24/6fe7fffffffdffeffeeffffcffffff7ff7g14/7fdfffefcffdffffff6feg12",
  "/7g13/df7fff5g23/7fffff7f7fff7fefffdg47/7f6fffffeg17/df7f5g17/7ffeffffffffdffe7f6fcfff",
  "4g11/eg19/ccg12/7f7ffe5fffef7ffffffffdffdff5ff7ffddfdg14/6ff7fffffdfffff7g14/7ff7g20/c",
  "cg10/effffffcfdfffef7g15/ddg20/effeffefffdg22/effeg37/dg16/dffffff5g28/57fffff7ffff5g5",
  "9/77g138/dffdfdfdg44/efeffeg13/dffffffdffcffffffefeffffdffffeeg129/eg30/efe7ff77fff7ef",
  "effe76fff7ffffffefe7g32/6ffff7f6e7fffeg15/efffffffffdg14/efe7fefffff7effff7g32/dfffffe",
  "ffcffffffefe7f7g18/dffffffdffffdg16/77ff7f757fffff7f7f757fdffffffff7ff7g35/7f7f7f5ff7f",
  "f7ff"]

/-- Packed bitset 25 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask25 : Nat := sunMask% [
  "g15/7f7g23/6g60/eff7g131/7g175/7g77/eg29/6fffff7g192/7g41/7ffff7fffff77g47/7ffff7g17/7",
  "fffffffff7f7g33/7g53/7f7fff7g13/eg42/effffeeg47/eg142/eg114/7ffffeg42/eg71/7ffff7fffff",
  "eg24/7g16/eeffffeg42/6g58/7fffff7fffff7g53/7g27/7f7g33/7f6fffffeg45/7f7fffffffff7g17/7",
  "g35/7g65/7g43/eg120/7g11/7g287/eg11/eg167/7ffff7fffffeg48/6ffff7fff7g47/7fffffff7eg53/",
  "eff7f7g51/7g11/7ff7g56/7fffff7ff"]

/-- Packed bitset 26 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask26 : Nat := sunMask% [
  "7g14/7g25/eg60/eff7g29/7g101/7g403/eg78/7g41/7ffff7ffffff7g52/7g17/7fffffffff7f7g29/7f",
  "ff7g53/7f7fff7g13/eg42/effffefffffeg42/eg142/eg47/efffffeg60/7g47/eg68/7ff7ffff7fffffe",
  "g24/eg16/eg48/6g34/7g35/7g53/7g27/7f7g33/7f6fffffeg45/7f7fffffffff7g284/7g11/7g287/eg1",
  "1/eg167/7ffff7g54/6ffff7fff7g44/eg10/7eg53/eff7f7g63/7ff7g56/7fffff7ff"]

/-- Packed bitset 27 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask27 : Nat := sunMask% [
  "7g11/7ff7g20/7ffff7g60/eff7g131/7g163/7g11/7g77/eg29/6g93/7g25/efffff7fffff7fffff7g45/",
  "7fffff7g50/7ffff7fffff7g48/7ffff7g17/7fffffffff7f7g29/7fff7g53/7f7fff7g13/eg35/effffff",
  "effffeg17/eg30/eg142/eg114/7g11/7ff7g32/eg20/7g61/eg24/7g16/efffffeffffff7g23/eg11/6g5",
  "8/7fffff7fffff7g53/7g27/7f7g35/6fffff6g11/eg33/7f7fffffffff7g14/7ff7g20/7ff7g11/7g14/7",
  "ff7g32/eg14/7g164/7g263/effffeg42/eg164/7ff7ffff7fffffeg15/7g32/6ffff7fff7g19/eg27/7fe",
  "fffff7eg53/eff7f7g48/7ff7f77ffffffff7f7g12/7ff7g35/7f7fff7ff7ff7ff"]

/-- Packed bitset 28 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask28 : Nat := sunMask% [
  "7g11/7ff7g20/7ffff77g59/eff7g29/7f7g33/7f7fffffeg45/7f7fffffffff7g175/7g227/eg78/7g41/",
  "7ffff7ffffff7g52/7g17/7fffffffff7f7g29/7fff7g53/7f7fff7g49/effffffeffffeg48/eg142/eg18",
  "3/7g47/7g38/7ff7g13/eg12/7g23/eg11/6g34/7g23/7g11/7g81/7f7g35/6fffffeg45/7f7fffffffff7",
  "g14/7ff7g20/7ff7g11/7g14/7ff7g20/eg26/7g164/7g11/7g251/eg35/eg179/7ffff7efffff7g14/7g3",
  "2/6ffff7fff7g47/7fffffff7effff7g48/effff7g48/7ff7g11/7f77g11/7ff7g37/7fff7fffff7ff"]

/-- Packed bitset 29 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask29 : Nat := sunMask% [
  "7g14/7fffffffeg17/e7g11/7g47/eff7g19/6fffffffff7f7g33/7f7g51/7f7fffffffff7g175/7g57/7g",
  "20/7g23/eg47/7fffffeg23/7g28/eg96/7g46/7ffffff7g35/7ffff7g11/7g17/7fffffffff7f7g33/7g5",
  "3/7f7fff7g31/eg12/effffeffffffeffffefffffeg42/eg142/eg17/eg29/eg41/eg129/7g11/7g38/eg1",
  "1/effffeg36/eg11/6g34/7g77/7g39/7f7g35/6fffffeg45/7f7fffffffff7g139/7fffffeg23/7g47/7g",
  "15/7g44/efffff7fffffefffff7g35/6g251/eg11/eg161/efffff7g11/7ffffeg24/7fffff7ffff7fffff",
  "f6ffff7fff7g44/eg11/eff7g38/effffeffffffeffffffff7g31/eg12/eg11/eff7f67g52/7fff7fffff7",
  "ff"]

/-- Packed bitset 30 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask30 : Nat := sunMask% [
  "7g14/7fffffffeg17/e7g82/6fffffffff7f7g33/7f7g63/7g385/eg96/7g46/7ffffff7g35/7ffff7g11/",
  "7g17/7fffffffff7f7g33/7g53/7f7fff7g31/eg24/effffefffffeg42/eg142/eg17/eg29/eg171/7g11/",
  "7g38/eg16/eg48/6g34/7g77/7g39/7f7g35/6fffffeg45/7f7fffffffff7g296/7g35/7g251/eg11/eg16",
  "1/efffff7g41/7fffff7ffff7ffffff6ffff7fff7g44/eg11/eff7g50/eg68/7g59/7fffff7ff"]

/-- Packed bitset 31 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask31 : Nat := sunMask% [
  "7g41/7g11/7g70/7fffffffff7f7g33/7f7g63/7g385/eg96/7g46/7g42/7ffff7g11/7g17/7fffffffff7",
  "f7g33/7g53/7f7g35/eg17/effffffeffffefffffeg42/eg362/7g11/7g38/eg11/effffeg48/6g34/7g11",
  "7/7f7g35/6fffffeg45/7f7fffffffff7g169/7g126/7g35/7g425/eg58/7ffffffeffff7g48/eg11/eg53",
  "/eg68/7g65/7ff"]

/-- Packed bitset 32 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask32 : Nat := sunMask% [
  "7g41/7g11/7g47/eg22/efffffffff7f7g33/7f7g51/7f7fffffffff7g385/eg96/7g46/7ffffff7g35/7f",
  "fff7g11/7g17/7fffffffff7f7g33/7g53/7f7g35/eg12/effffeffffffeg53/eg362/7g11/7g38/eg16/e",
  "g36/eg11/6g34/7g117/7f7g35/6fffffeg45/7f7fffffffff7g139/7g29/7g114/7g11/7g35/7g448/eg3",
  "5/7g11/7g48/eg11/eff7g43/effffffeg68/7ff7g62/7ff"]

/-- Packed bitset 33 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask33 : Nat := sunMask% [
  "7g41/7g82/7fffffffff7f7g33/7f7g53/7fffffffff7g385/eg96/7g46/7g42/7ffff7g11/7g17/7fffff",
  "ffff7f7g33/7g53/7f7g35/eg24/eg53/eg374/7g50/effffeg36/eg11/6g34/7g117/7f7g35/6fffffeg4",
  "5/7f7fffffffff7g169/7g47/7g72/efffff7g35/6g484/7ffffffeffff7g60/eff7g38/effffeffffffeg",
  "40/eg96/"]

/-- Packed bitset 34 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask34 : Nat := sunMask% [
  "7ffffdfffffd7ff7fdffffff7df7f5ffffff7cf7f56efff5eg24/dfffdffffff6ffff7fdf7f5ffffffecf7",
  "f77dg10/5fd7ffdfffff5fd7fffffffff5dg10/ddfffefdffff7f7ffd5g10/6g17/e5dg15/55f7ffffffff",
  "6fd7g122/7ffff7g18/7g11/55fff7f7dffdf7fff7fffff7ffffff7ffff7g12/dg16/dddg10/77dfffffff",
  "ffdfffff55dff7ffffff55fff7fffffffefffeg30/dddfffffffff57dff7fcdffffffffe55dg17/dff4fff",
  "ffffff7f5g20/dff4fffff5fffff7fffff4g17/dg11/6ffd7f5fffffffff7f7ffdfffffdg27/7ffff7g12/",
  "7ffff7e7fff6f6fff6g24/77fff76ffff7fffffe66fff7g13/5f7f7fffffffff7f7fffffffff7f5g13/7ff",
  "f5fff7g21/ddffdfffffff5dffffdd7f5fffffff5f7f7f5fffff7f7fffefffeg18/7ff7f7ffffff7efff6f",
  "fffffeff7f6g15/7feg12/7ffff67ff7f7ffffff6ef7f7ffffff7ff7fffcdfffdffffffddfffffffffdddg",
  "10/cdg16/eg10/effffffdg10/cdffffccg16/dcdffffefffffcfffeg35/cg17/dg11/eg13/dfffffcfffd",
  "fffffcg13/effff5cdfffffffff55d7ffffffff5fd7g14/66dfffe7f7g17/7ffdddfffffffffcdffff4cf7",
  "fffffffffdg21/dfffffdg12/7ff7fdffffff7fd7ffefdffdfffffefffffcffffff6ff7f6fffffdg12/efd",
  "ffdfffffc6fd7f7ffffffffdffff7fff5fffffdf7fff5fffffff7fff5fffffff7fff5fffff7f7fffef7fff",
  "cg11/7fffffdfffffff7fff6fefffffffffcf7fff7f6fffffeffffffdg10/df7f5ffffff75f7f5ffffffdf",
  "ffff66fff5e7fff6d4fff4fffffffff7f6dddffdffffff7ffff6fcd7f5fffffe66f7f77fdfff66f7ff5ddf",
  "ffdfffff7ff7ffffffffdfd7ffffffff7ef7fffefffffff7g14/7ff7g20/4cd7ffffffff4cffffdcdffffe",
  "f7fff5fff5fffffff5fff5fffffff7g11/7fffff7fff5g23/7g17/7fffff5fffffdfffffffdfffff7fffff",
  "ddfffdffffff5dfffffffff5ddfffffffffdfffff57dffff7ffffdg18/ddg15/6ddg15/dfdfff67dg124/4",
  "f7fcffffffffdffdg19/4d7f4f6fff5g37/5dff7fcd7f5fffffcf5dff7f5dffffed7g123/ef7f6g18/77f7",
  "f7fffffffef7f67ffff7e7f7f6f6fff6fffffffff7g19/77ff7f7ffffff6ef7f7feffff66ffffffd7f6fff",
  "ffffff7g22/d7f6effff7eff7f7g20/dg14/7fff7ffffffffefd7f7ffdg21/ddfff5ffffff55g10/5cf7f7",
  "46fffde7f7f6d4g10/6ff7feg12/4ffff6g11/d6ef7f7deffff6ef7ff"]

/-- Packed bitset 35 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask35 : Nat := sunMask% [
  "7ffffdffffff7ff7fdffffff7df7f7ffffff7ffff77eg47/dg10/eff7fffdg59/7f7fff7g49/7g175/7g11",
  "/7g78/d5dff7ffffffd7g15/eg42/dfdffffcdg29/dffdfffffffff7g22/dffcfffff7fffff7fffff7g45/",
  "7g38/7ffff7g12/7ffff7f7fff7g48/7ffff7g17/7fffffffff7f7g29/5fff7g34/dfffffdffdfffffffff",
  "7f7fdfffffff7fffffffeg35/effffffeffffeg17/eg173/eg35/cg17/dg11/eg19/dfffdfffffcg18/5fd",
  "fffffffff5fd7g32/eg20/7g14/dfffffdg34/dfffffdg12/7ff7fdffffff7fd7ffeffffdfffffefffffef",
  "fffff6ff7feg18/effffdffffff6g22/5fffffdf7fff5fffffff7fff5g11/5fffff7f7fffffffffcg31/ef",
  "ffffffffcfffff7fefffffeg17/df7f7fffffffff7f7g13/efffffffff6fcfff6g11/eg19/cdg12/7f7fff",
  "ffffef7ff7fffffdffffffff7ffffffffdff7ffffffff7ff7fffefffffff7g14/7ff7g20/eeg10/effffff",
  "cfffffef7g15/5fff5fffffff7g17/7fff7g53/dfffffffdfffff7g10/dffffff5g10/5g11/dfffff57fff",
  "ff7ffffdg59/77g486/dg36/7f6effff7effff7g48/eff7f7g24/ddg10/55g10/5ff7f757fffff7f7f7d7g",
  "10/7ff7g31/dfff7f7ffffff7ff7ff"]

/-- Packed bitset 36 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask36 : Nat := sunMask% [
  "7g11/7ffffdg11/7ffffff7ffff77g52/dg39/7g35/7g53/7g11/7g127/7g35/7fffffdfffff7g78/dg11/",
  "dg97/dff5fffffffff7f5g23/efffff7fffff7fffffdg32/dffdfffffffff7ffffdg56/7g36/7g22/7g17/",
  "7fffffffff7f7g29/5fff7g34/dfffffdffdfffffffff7f7g53/effffffeg22/eg30/eg142/eg53/dg11/e",
  "g23/dg24/5fdg66/7g14/dg40/dg21/7fdffffff7ff7fffffffdg11/dffffff7g25/dffdffffff7g28/dff",
  "fff5g11/5g11/7fffff7fffffefffffcg75/7f5fffffffff7f5g17/deffff6dffffcg11/eg12/7fffffffd",
  "fffffffff6ff7f7ffdfff6ff7ffffffffdg20/7ffffffff7ff7g11/7g14/7ff7g20/cg26/7g19/5g29/5g4",
  "7/dg30/dg35/5g11/dg199/dffdg21/7f6g50/dffdg11/7g173/efffff7g11/efffffffff7g37/7g51/7ff",
  "ffffffeff7g50/efffffffdg21/dffffdffffffdg11/7ff7fffffffdfff7ffdg11/7ff7g14/5g20/7fffff",
  "fff7ff7ff"]

/-- Packed bitset 37 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask37 : Nat := sunMask% [
  "g25/dg11/efff5eefff5eg35/effffffdg10/eeg42/dg11/dfffefdffff7f7fff5g28/efdg16/5g10/eg13",
  "0/7g35/7g11/7fffff7g73/7fff7ffffffd7g11/efffeg49/cfffffffffefdg21/efffffffff7f7g23/6g1",
  "1/7fffff6g32/dg12/7f7ffdg58/7fff7g49/7fff7g17/7fffffffff7f7g29/5fff7g34/dfffffdffdffff",
  "fffdf7f7fffffffff7g123/eg35/edg52/cg17/cdg10/efffeg35/cg17/dg11/eg19/cfffdfffffcg33/7g",
  "32/eff7g17/7g14/cg62/7g14/efdffdfffffefffffeffffffeffffeg23/dffffffefdg16/7fff7fffffff",
  "7fff7fffffff7g11/7fff5fffff7f7fffef7fffcg31/efffffffffdfffffffefffffeg19/7f7fffffff7f7",
  "g21/7fff6f6fff6g11/eg30/eef7f7ffffffe6f7g26/dfd7fffffffffefffffefffffff7g17/7g20/ccdff",
  "fffffffecffffdcdffffef7fff7fff7g11/7fffffff7g11/7fffffffff7g53/dfffffffdfffff7g17/7g29",
  "/7dffff7g41/ddg17/dffff7g522/dffeefffffeff7g50/efffffffdg33/d5g10/dffff7f7fffff7ffffd5",
  "g28/dg16/dfffff7dg11/"]

/-- Packed bitset 38 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask38 : Nat := sunMask% [
  "g11/dg13/dg21/5eg24/dfffdg13/dfffdfffffffefff7fdg36/dg17/dffff7f7fff5g30/dg16/5g141/7g",
  "38/dffdf7fff7g72/dg18/dg46/ddg17/cg11/dg21/7fffffffff7f7g29/dfffff7fffffcg17/dg14/dff7",
  "fffffffff7f7ffdg56/7f7fff7g49/7fff7g17/7fffffffff7f7g29/5fff7g22/dffdffffffffdfffffdff",
  "5fffffffff7f7fffffffff7g301/dg35/dg39/7g56/dfdfffffffffdg62/7g43/7fffffdg17/dffffffffd",
  "7f7g25/7fff7fffffff7g21/7f7fffefffffcg11/7fffffdg13/eg23/eg19/7f7fffffff7f7g20/e7fff6d",
  "4fffcg11/6fddffdg13/ddfffffffffeff7f7ffdfffe6f7ffffffffdg20/7g23/7g38/ccg16/dcfffffef7",
  "g15/7fff7fffffff7g21/5g23/7g37/dfffff7g17/7g30/dffff7g24/dg15/eddg17/dfffe7g171/5g44/d",
  "ff7ffffffffdff7g133/efffeg19/7f7g21/7fff6f6fffeg35/7fffffffef7f7fefffff6fffffffffeffff",
  "fffff7g32/eff7g22/dg27/eg42/5g21/de7fff6ddg10/effffeg12/dg22/7dfffffefffff"]

/-- Packed bitset 39 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask39 : Nat := sunMask% [
  "7fdfffecfffd7dfffdfeffffecfffdg12/7fdff5fdg41/dfffdfffffffedfff7dfff5ffffffffdffdfdfff",
  "dfff7f5fffffffddffdg14/dffff5f7f5f7fffcffffffffdg16/ddff7f5fff7fffffff5f7f5fffffffff7g",
  "127/7g38/dffdf5fff5f5fffdg44/dffdf7dff5g12/eeffff75fffffeffffecg59/dffffecg11/7fffff5f",
  "fff77ffff7fdff5ffffff7ff7f5fffffeg18/7ffff5effff57ffffdg11/4g17/77fdff5ffffff7ff7f76fd",
  "fff6g52/7f7g39/777fff7g11/7g14/dff7fffffffff7f7g11/dg17/5fff7g16/dffdg14/dg17/d7f7ffdg",
  "16/eg11/efffeg24/eff7g19/eg12/7ffff77ffff7ffffff6ef7ff6efff7g131/dg47/dg17/dg23/dg11/d",
  "g14/dffffcg41/7g35/dg17/dg13/7ffffdffdg23/dg14/dffdg11/dffffff7ffff5g17/7ffdff5ffffff7",
  "fd7fd7fdff5g19/5fff5fefffefdfffdg17/df5fffcfffffcg11/dg19/4g17/5fff5feg17/df7f5ffffffe",
  "cfffdg12/7ffff5e5fff4f4fffcg11/4g12/7ffff7ffdfffffffff6ff7f7ffdff566f7ffffffffeg12/eg2",
  "2/7ffffffff7g14/7g23/6eg16/eeffff6ef7g15/5fff5g29/5g23/5g13/dfff7f7fff5g13/5g16/ecffff",
  "f5fffffeffffeeg16/77dfffe5ffff7g35/6cdg17/dfff66ffffffdfffefffff7g11/eeg16/77fffff5f7f",
  "ffeg29/ddffffeg10/6fdfff66ffff6ff7g19/5ffffffffdffdg14/dff5g20/dff5g20/dff7ffffffffdff",
  "5fffff7g11/5fcfffdf7f7f7fffffefcfffdg19/5g21/5g19/dfffdfffffffefffdf4fffff6f7g21/effff",
  "feg17/7g11/6fffeg29/7fffff7fffffffef7f7fefffff6f7ffffdffdfffffffff7fdg30/eff7fdg32/dff",
  "feffffdffffffefdffdefdffdg18/7ffffdfefffeecg21/de7fffefefffcffffff6ffffeg12/7g18/cfffd",
  "eeffff6effff"]

/-- Packed bitset 40 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask40 : Nat := sunMask% [
  "7g11/7g29/7g92/7f7g33/7f7g51/7f7fffffffff7g127/7g47/7g78/7g77/eg23/7g28/eg143/7g42/7ff",
  "ff7g11/7g17/7fffffffff7f7g29/7fff7g53/7f7g35/eg24/eg53/eg374/7g68/7g35/7g34/7fffffeg29",
  "/efffffeg75/7f7g24/7g10/6fffffeg24/7g17/6ff7f7ffffff6ff7g44/7ffffffff7g14/7g23/6g26/7g",
  "19/7g29/7g47/7g66/7g11/7g35/6g23/eg142/7g29/7g59/7g191/eg35/7g11/7g27/7g32/eff7g50/eg4",
  "0/eg24/effffeg12/7g17/7g29/6fffff"]

/-- Packed bitset 41 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask41 : Nat := sunMask% [
  "g24/eg17/7g128/7f7g51/7f7fffffffff7g175/7g78/7g11/eg65/eg23/7g28/eg143/7g42/7ffff7g11/",
  "7g27/7f7g33/7g53/7f7g35/eg24/eg53/eg374/7g139/7g35/eg81/7f7g24/7g10/6g30/7g17/6ff7f7ff",
  "ffff6ff7g169/7g47/7g48/eg17/7fffffeg41/6g23/eg17/7g11/eg17/7ffffffff7g50/6g11/6ff7g19/",
  "7g29/7g59/7g227/7g11/7g60/eff7g38/eg11/eg40/eeg95/"]

/-- Packed bitset 42 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask42 : Nat := sunMask% [
  "ffffffeffffdfdfffdfffffffefffdg17/5g43/dfffdfffffffefffffdg35/ddg17/dffff7f7g34/dffffd",
  "g11/5f7g11/7g166/dffdf7fff7g79/dg11/cg65/cg45/5fffffeg23/5fffff7g17/4g20/dffdfffffffff",
  "7f7ffdg56/7f7g45/7g11/7g27/7f7g29/5fff7g19/dg14/dg18/7f7ffdg320/dg23/dg109/dg17/dg149/",
  "7fff5fffffefffffdg19/7fffeg37/eg23/eg19/7f5fffffffcfffdg18/effff6g17/4g30/eff7f7ffdfff",
  "e6f7ffffffffeg44/7g38/eeg17/efffffef7g15/5fff5g29/5g23/5g13/dfffffffff5g13/dg16/efffff",
  "f5g11/eg18/dffff7g40/ecdg17/dfffe6g141/5g29/5g44/dff7ffffffffdff7g23/df7f7f7fffffffcg2",
  "3/7g21/5g31/efffffcfffffff7g27/eg69/7fffffffef7f7fffffff6g19/7g32/eff7g38/eg11/eg34/df",
  "ffffefdg21/de7fffeg12/effffeg42/efffff"]

/-- Packed bitset 43 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask43 : Nat := sunMask% [
  "ffffffefffff7g29/7g88/dfffffdffffffffdffdg14/dffffff7g37/7g15/7f5fffffffff7g166/dffdff",
  "fff5g50/dffdffdff5g18/7g11/eg65/eg23/7g22/dfffffeg23/deffffdg17/dg20/dffdg12/efdg98/77",
  "ffff7g11/7g27/7f7g33/7g19/dg32/d7f7ffdg32/eg24/eg53/efffffeg184/dg17/dg23/dg11/dg269/5",
  "g11/dg17/dfffffcg17/dg41/dg21/7f5ffffffeffffdg23/4g17/5g12/7ffff7g12/6ff7f7ffdff56ff7g",
  "44/7ffffffff7g14/7g23/6g17/efffff6g52/5g23/5g17/7fffff5g30/eg17/eg23/eg41/6fdg17/dg146",
  "/5g26/dff5g23/7g32/dff5fffff7g17/dfff7f7g11/dg41/5g35/dfffffffff7g91/7fffff7fffffffff7",
  "f7fffffffff7g17/7fdg30/eff7fdg41/dffffffeffffdg24/7ffffdfffffeeg22/deffffeg12/7g40/dff",
  "ffff6fffff"]

/-- Packed bitset 44 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask44 : Nat := sunMask% [
  "cceccd5c6c4d4564c5646c6f447fcff4644ff4644d446445e6e6f7ffffff557d55f7fff7eeeeef66f6675d",
  "f55f446f67g12/7e6f5f66f66fcecccc5c4cc4454f44f4446e5f55cf44444544644cccfccce76667fccccc",
  "55ffdd7ff666fffffff6f6665ff55f55ffc444544445d447fd4f5f66f66eccfdcf5cf54445f54465f5fecc",
  "fdcfffffffccf54c44f544efff6f4ff5c6ffffff6ff776ccfdcc66f76e5df57f66ff66ccfdcc77f7775cff",
  "5f6ef76effffff7ff777ffffff7f7f7f7ff7ff7f7777fff77f7f7777ff7777ffffff7f77f7g12/7ff77fff",
  "f77f7f7f777f77777ff7777f7f7f7ff77fcceccc5c6c44456f44646c7f447ccf546c54667e6e446c44eeee",
  "eec4ecff557d5567fe6ffcedcc77ff777dfd7f757f55447c44ccecceffffff76ff6fdcefecfc6cf46f6d7f",
  "647c6e447cfffc6c64646c6c54ec64e66e76446c64757d75ffffffcfecec66fe66fdfdfff46f6444fc6466",
  "fe665cef7fffffffeeeeee7e6e66676e66666e7e667eff66ef66g12/e66e66666e66777f7767fe66fefeee",
  "66fe667fffff676f6f667f6666ee667f7f7fe6fe6efcfcccfe6666fd4444fc44fefc54cffc4644fcf44cfd",
  "4c44fe6666fc4444fd5555fff766fccccffef666fdf55ffc4f54ff5464fcf446fc4f7ffefefeeeeeee5c44",
  "744d4464e4456e54d4ef44446444c4ecccccece666e6ffffff57557567f6f6cfccfc66f6f7ddfdfff44f65",
  "4554e475dd77ffffff66f67edeccfc5c445445445464547fccdfdff4445444445c666676e6677655575555",
  "5555effeffccccdc66f6767df55fffffff555555ffffffdccfdf66f67efcfccefc4444ff4444ff446effff",
  "fffc4444fc444cf54444f66666f45f54fffffff7f666fcccccf6f76efdff5ff4ff44f45464f4f456fe4f5f",
  "ffffffceccef5e446447f4646644fe5755ff6666764e4ffc666465e66666464464575f77f7f766dffcee66",
  "f6f65ff77f464fe44f54f44ee4e65fff7f77f77fccccccfeffc6f5f44464f46e44f4df444444cccccc5444",
  "44e666ee66e66e57555567f666ccccceeefefefdfddf54ff5444744444c4cffccf5ff6f66eccfecc5df755",
  "55f75574ff6e67f7ef66f666ffffff66f666e6f66644f65455f75567ff66ccfecc66f66fddf75f4cff6444",
  "f64444f646ffffff66f66feeefef7e6776f7776666776ee6f7ef6f676666676ffffffff66f66777f77ffff",
  "fff7f766eeefef66f7667ff77feeefee66f76666e7677f7f7f66f7eeccccfc5f54f445c4f46544fe4454ff",
  "64f4f44444fcf444f4e766f64444f455d5f567f6f6efeefff6f7f65df5ffcccffc4457fcccccffdc4fff66",
  "f6feefcccfffcccfffcfccefcceeeffeffeffcccefcccfeffeeeffffffefccccffffffeffeeeeffccceffe",
  "eeffffffefcfcceffccceffeeeffcfdffffeeecceccc5c644445e444f46c6ef474cf4464f44564ce4d6464",
  "ffffff4464fd557f55e7f667feeccc66f766ddf55fccefccf4f44444ef467e6fff66f66efcccccfc4c44f5",
  "4f56f4446ff557fffffffff4446cf44444fe666ef44c44f77777f7f666fffffff6f6f6fdf5dff66f66f454",
  "6ef4c446ff4f5ffff66eg240/eeeefe5d55f54544f464f4fe4454ffccccfc44c4fffffffff6f6f65755f7d",
  "555ffeffefeccccfc67f6f65df5ff444ff4445cf444c4f6ffffff66f6fecffcec5ff4c46fff666ff46f4ff",
  "4cfdff4464ff4fcffffffeffff66ff6665ff5556ff666dffccdffffff5ff55f4fff444ff4444ff4465fff5",
  "fffffffcfcccfffffff45c44465c56e45d4cff5cf4455f55d45ef44f7e6ef4dc46455d557efffeeefeeee6",
  "7f666ddfddf45cffc5fd44445c6e6ddcfdf77f6fe"]

/-- Packed bitset 45 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask45 : Nat := sunMask% [
  "cceccd5c644545644564646f447fcff4644ff4644d446445e666f7ffffff557555f7fff7eeeeef66f6675d",
  "f55f446f67g12/5c6f5f66f66fcccccc5c4444454f44f4446e5f55cf44444544444cccfccce76667fccccc",
  "55ff557ff666fffffff6f6665ff55f55ff4444544445d447fd4f5f66f66eccfdcf5cf54445f54465f5fecc",
  "fdcfffffff44f54c44f544efff6f4ff546ffffff6ff776ccfdcc66f7665df55f66ff66ccfdcc77f7775cff",
  "5f66f76effffff7f7777ffffff7f7f7f7ff7ff7f77777ff77f7f7777ff7777ffffff7f7777g12/7ff7777f",
  "f77f7f7f777f77777ff7777f7f7f7ff77fcceccc5c6c44456f44646c7f447ccf546c54667e6e446c44eeee",
  "ee446cff557d5567fe6ffcedcc77ff775dfd5f557f55447c44ccecceffffff76ff6fdcefecfc6cf44f6d7f",
  "647c6e447cfff46c64446c6c546c64e66e76446c64557d75ffffffcfecec66fe66fdfd7ff46f64447c6466",
  "fe665c6f7fffffffeeeeee7e6e66676e66666e7e667eff666f66g12/e66e66666e66777f7767fe66fefeee",
  "66fe667fffff676f6f667f6666ee667f7f7f66fe6efcfcccfe6666fd4444fc44fefc54cffc4444fcf44cfd",
  "4444fe6666fc4444fd5555fff766fccccffef666fdf55ffc4f54ff5464fcf446fc4f7ffef6feeeeeee5c44",
  "7445446464456e5454ef44446444446cccccece66666ffffff55557567f6f6cfccfc66f677ddfdfff44f65",
  "45546455d577ffffff66f67edcccdc5c445445445464547fccdfdff4445444445c666676e6677655555555",
  "5555effeffccccdc66f6765df55fffffff555555ffffffdccfdf66f67efcfccefc4444ff4444ff446effff",
  "fff44444f4444cf54444f66666f45f54fffffff7f666fcccccf6f766fdff5ff4ff44f45464f4f456fc4f5f",
  "ffffffceccef5e446447f4646644fe5755ff666676464ffc464465e66666464464575f77f7f766dffcee66",
  "f6f65ff57f464f644f54f446c4665fff7f77f77fccccccfcff46f5f44464f46e44f4df444444cccccc5444",
  "44e6666666666655555567f666ccccceeefefefdfddf54ff5444544444c44ffc4f5ff6f66eccfecc5df755",
  "55f75574ff6e67f7ef66f666ffffff66f666e6f66644f65455f75567ff66ccfecc66f66f5df75f44ff6444",
  "f64444f646ffffff66f66feeefef7e6776f7776666776e66f7ef6f676666676ffffffff66766777777ffff",
  "fff7f766eeefef66f7667ff77feeefee66776666e7677f7f7f66f76eccccfc5f54f44544f46544fe4454ff",
  "44f4f44444fcf444f4e766f64444f45555f567f6f6efeefff6f7f65df5ffcccffc4455f4ccccff5c4fff66",
  "f6feefcccfffcccfffcfccefcceeeffeffefdcccefcccfeffeeeffffffefccccffffffeffeeeeffccceffe",
  "eeffffffefcfcceffccceffeeeffcfdffffeeecceccc5c6444456444f4646ef474cf4464f445644e456444",
  "ffffff4464f5557f5567f667fceccc66f7665df55fccefccf4f44444ef467e6fff66f66efcccccfc4444f5",
  "4f56f4446ff555dffffffff4444cf44444f66666f44444f77777f7f666fffffff6f6f6fdf55ff66f66f454",
  "66f4c446ff4f5ffff66eg240/eeeefe5d55f54544f464f4fe4454ffccccfc4444fffffffff6f6f65555f75",
  "555ffeffefeccccfc67f6f65df5ff444ff44454f444c4f6ffffff66f6fecffccc5ff4446fff666ff46f4ff",
  "4cf5ff4464ff4fcffffffeffff66ff6665ff5556ff666dffccdffffff5ff55f4fff444ff4444ff4465fff5",
  "fffffffcdcccfffffff45c44465c56e45d4cff5cf4455f55d45cf44f7e66f45c44455d557efffeeefeeee6",
  "7f666ddfddf45cff45fd44445c466ddcfdf77f6fe"]

/-- Packed bitset 46 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask46 : Nat := sunMask% [
  "fdeg11/7ff77cefff74g23/6f7f7g13/7fff7feg10/5dg22/7fefff77f7g140/edffffedg11/dg16/eg11/",
  "efffffddfffff7ffffddg10/cg11/ddffffeg23/7g95/7ffffffceffcg12/eceg15/eefffffffffdeefefe",
  "fcfeffdg14/dfcg24/cfecfefffffffeffffdcfffcg12/7dfdff55fdffffffffecfeff5ffff4e6fffeeffe",
  "fffdfdffffffffcffdfc76fff7fdg10/44fcfffffef65cg28/eeeg27/effef6g12/67fefefefffe7ffff67",
  "fffffe7efff66ffffefeefe7g10/efcfffcffffffff77f7fcfffffcfdg16/4ff4fef7f6fccffffdfdfffff",
  "ffffcdffffffff6fdffffffeff7fffffffff5f6feeg131/dffeg12/6cg16/4c5fff6f7ff6e6fffefffff7d",
  "dffffefffffccfffffefffffdg10/57g10/dcffff66g18/77ffffedg15/c5fffffdefefefffffe5ffeffff",
  "fffff6fefffffffef7fffdg11/cf6fffff5g14/cfcg14/77ffdg14/4fffff6ff6ffeff6f6ffc7ffdfdffff",
  "ff7ffdffcfe7ff6f6ffffffefeff75ff4fdcfe6f6g12/ccdffeg12/6cffffccg10/cfffff5f4ffceefffee",
  "feffedfdfff67fffecfdffefefffefdfffff7fff7ffffffffcg20/eg13/cfffff7g21/ef6f6fef6f6fefdf",
  "ffff7fffefffefcf6f6g15/5f6fdfff6fefffffffef7g16/77f7fffffff7f7g10/77fffffffff7fff6f77f",
  "f7fffffffff7fffefffff7f7g22/e7f7fffffffeffffcfcffdfffffffff7f76dedff66feg16/66fff7fef7",
  "f446ffffffff67fff7fffffff6fff75dg10/44f7fddfccffffffff66f6ffefcg15/efedg25/effffffefee",
  "ffffffffeffefefffffffffeg20/effefeffeg24/7g11/dg10/77g15/d77fffdfffff7fffffffdfdffffff",
  "fdg11/5fdfdg13/7f7ffffdffdffffffff7ff7fffffff5g11/e7fffff4ff4fffffffdfffcfffffff7fff7f",
  "ffffff6fff6g13/4fffffffff6ffeffffffffeg360/cg20/dff5ffdffffffff6ffeffffffffeffff6fffff",
  "fdfffff6ffff6dffdg19/7ffffffeffef65g131/"]

/-- Packed bitset 47 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask47 : Nat := sunMask% [
  "g17/7g33/7f7g17/7g45/7g356/7g80/dg26/dffdg53/eg14/effeg38/effefffffef7g137/dfffffffff7",
  "f7fffffffffdg19/5ffffffffcg17/dg17/eg12/5f7ffeg131/dg15/eg19/dfffffffffeg59/dfffff7g25",
  "/eg17/dg17/dg42/eg20/cfcg33/dfffff6ffffffff6ffffdg12/7fffffcff7ffeg10/effffff4ffcff6g1",
  "4/dg23/dg11/dfffff5ffffdg18/7g104/6fffffeg17/efdfffeg17/efdg33/7f7fffffffff7g31/7g45/7",
  "f7g12/cfdg14/7ffffffeffeg28/deffffffff6ffff7g33/eg11/6ffefcg17/eg33/efeg12/eg11/eg23/e",
  "ffffeg47/77g16/7g18/dfdg23/dg35/7g20/7fffffeff7g11/dg47/7ffeg396/dg25/7g21/dg31/7g132/"]

/-- Packed bitset 48 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask48 : Nat := sunMask% [
  "fdg15/7fffffff5g23/ef7f7g205/dfffffdg11/dg70/dg29/7g161/dg41/dffdg14/ddfffdg12/7dffff5",
  "ffdfffffffffcfeffdffffdf7ffffeffefffdfdg32/6ffcfffffef7feg76/effeg20/efefffffffffefeg1",
  "6/cfffdffffffff77f7fdfffffffdg19/5g13/dg30/eg12/7f7feeg131/dg15/6dg17/cdfff6ffff7eefff",
  "ffffff7ddg34/7g11/dcffff76g24/eg17/dg17/dg12/eg29/efffffdg14/cfcg14/77g17/dfffff6fffff",
  "eff6ffffdfffdfdffffff7g11/eg10/efff7ff4fdcfeeg14/ecdg15/6dfffffdg16/7fcfffeeffffefefff",
  "ffdfff6g37/eg34/dfffff7g23/7f6fff6fffffdg37/efdfff6fffffffffeg19/7f7fffffff7f7g21/7fff",
  "7f7fff7g45/7f7fffffffeffffcfdffdfffffffff7f76dfffff7g27/7f4deffffffff6g29/effffddfdcff",
  "fffffff6f6ffefeg15/efeg33/efeg12/eg11/eg20/effeffffeg24/7g22/77g15/d7ffffdg39/dg13/7f7",
  "ffffdffdffffffff7ff7fffffff5g11/e7fffffcff7fffffffdfffdg47/7ffeg369/eg47/effff7g12/eg3",
  "5/effef7g132/"]

/-- Packed bitset 49 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask49 : Nat := sunMask% [
  "fdeg11/7ff7feffff7cg25/7f7g17/7g36/7fffff7g149/edg11/dg16/eg11/eg29/cg17/eg126/eeg33/e",
  "efffffffffdfffeffffffffdg14/dfdg24/cffcfffffffffefffffdfffdg19/dfdfffffffffdffffdffffd",
  "ffffffeffefffdfdg11/dg20/cffcfffffef7g133/cfffdfffffffff7f7fefffffcfdg16/dff5fffffffef",
  "ffffffdg10/dg17/eg12/7f7g134/dg15/eeg16/4cdfff6ffff7g11/7ddffffeg29/dg17/76g41/e5fffff",
  "defffffffffe7g12/7g27/efeg20/cfcg14/7g18/cfffff6ffefffff6f7ffe7ffdfdffffff7g11/eg10/ef",
  "ffdff4ffcffff7g13/cg17/effffdg11/dg23/dffffff7g71/eg31/6fff6f6fffffffff7fffffffefdg19/",
  "dfeg15/ef7g17/7f7g37/7fff7fffffffff7g35/7f7fffffffeffffcfdffdg11/7effffffeg19/6fffffff",
  "ff6f6ffffffffe7fff7g42/66f6ffeg17/eg35/effeffffffffeffeg11/eg20/effeg53/7g17/7fffdffff",
  "f7fffffffdfdg19/5fdg34/7ff7fffffffdg11/e7ffffffff7g49/cfffffffff7g372/cg52/7ffffffdfff",
  "ffeffff7fffdg26/effeff5g131/"]

/-- Packed bitset 50 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask50 : Nat := sunMask% [
  "fdg15/7fffffffdg25/7f7g17/7feg191/dg11/dg35/dg185/eg17/efffffffffdfffefefefeg17/dfdg27",
  "/cfeg13/dg23/dfdfffffffffdfffffffffcfffffffffefffffdg11/dg21/7fcfffffef6g31/eg31/ef6g1",
  "3/7fefefefffffffffeffffffffeffff6fffffffefeg11/efcg13/7f7fefffffdfdg16/cff4fff7f6fffff",
  "ffffdfffffffffcdffffffffeffffffffeff7fffffffff7f6feg132/dg16/eg17/cdffffffff6fffffeg19",
  "/cg23/7g11/cfffff6g42/5ffffffffeffffffff7g12/6feg27/efffff5g16/cg14/7g33/6f6ffe7ffffdf",
  "fffff7g11/eg10/effffff4fffff6f6g13/cdg16/efffffdg18/dg17/dffff7g23/7g75/efff6fff7f6g13",
  "/efffefdg19/5f6fffff6fefffffffef7g17/7f7g35/6f7g13/7fffeg31/7f7fffffffeffffffcg12/7f7g",
  "26/eg10/6f6fffffffff7fff7g25/4f7g15/6f6g49/efffffffffeg11/efefffffffffeg23/efeg51/7g17",
  "/7fffffffff7fffffffdfdg19/5fdg15/7f7g16/7ff7fffffffdg11/e7fffffdff6g35/eg13/cfffffffff",
  "eg11/eg399/eg13/6g17/6fffdg19/7fffffffffef6g132/"]

/-- Packed bitset 51 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask51 : Nat := sunMask% [
  "ccfffdfffffffff7f76ffdff7dg11/cf5fd4ffff5eef7f7g11/7fffff7g12/5ffdg20/7fffff7ff7ffcecg",
  "10/77ffffceeff5f57fffffffff577ffcg12/ceeff57ffff7ff6g14/5fffffdfffff4d56ffc5feffff6fff",
  "67ffffcdg11/7f7ff6dfdfeddfdfffffffffdf5fdcffff5ffffffdff5f7ffffff6ff7feddfffdffffffdff",
  "dff67fff6cdfdfcf7f7f75dffff6ff7feg18/7fffff7g28/7ffffffff7ff7g26/7ff7g11/7ffffff7g18/7",
  "7ff76cecffd57fffffffff767ffe5ffff5eefefef4fcffdf7ff5fffffffdfdfdffffff7ffdff757ffdffff",
  "ffeeeefeg12/dcfffcg12/6cfcfe5ffdffffffff76fffedffffde6fff6ddfcf7f7fdf5ffffffdffdfdg13/",
  "dfff74cfcf6e7fef65cg27/76eeefe7g23/e6fef6feeeff777ff767fef6g12/7fffff67efffee7ff6eeeef",
  "efffffff6fefefcfffcffffffff77f7fcfcfefffdfffffffffdf5fdfffff5fef6g10/55f5fffff6fddg12/",
  "dffff4ff4fffffffcf6f6fe6g129/dedffeffffffff77f76cfcffdddfffffffff5455fe6ffff7eefffed55",
  "7f75775ffeffeffddg10/7ffdffffffff7d55f7ffffffdcdg10/cfffeg14/ecg16/ddfcg14/dffdfffffff",
  "ffefeg19/cfffcfcdefcfefdfffecfffffffffcfcg14/76fecfe5fdfffffffff5f5ffc6fefffeff6f6ffcc",
  "fd5f5ff7fff7f6dg11/5fffff4f4fff4f54f4dfecfeg12/edcffdfffffff7f7f76cfcfe75f7fffffffffcf",
  "dfcffcffdfefefeffeeff7fdff767f6fefdfdg11/dff76fff46c74f4e4c4g11/efefffffcfffffffff7f7f",
  "ffffef7g21/7f7f6f6f7f6f5f7f7f5f7fff7fffffdg13/efff4fef6f5f6f6f6fffffffef6g15/7f7f7ffff",
  "fef7f7g21/6fff6f7fff7fffffff7f7f6g19/efffefffffff6f7f7fffffff6f7ffcfcffdfffffffff7f76d",
  "efff5555g16/cff5f7f6f7d757f577f7f767f6f7g12/5ffdffcccffd4c57fdccccffdc4fff66f6g23/dg17",
  "/dg17/dfdg17/dg21/dfdg31/7f7f7fdecg16/75ffffeff7ffffffff64fff77ff5f7f6f7fffdfdffffffff",
  "fdfffdeffdfff4f5f5eff7ff6ffff7f7g482/eg17/effcfffff5g11/5feffffffeffff6fffff7fff7f7fff",
  "ffffffdg19/6eff4f6eff6f6g12/cg17/6dfffe55f7ffffffff55f7fd4ffffff7f6ffddf6ff57f7f7g18/d",
  "ffffffdffff5ff6fce7f6f6ddffff7ff7ff"]

/-- Packed bitset 52 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask52 : Nat := sunMask% [
  "fdg15/7fffffffdg21/7fefff7g324/7g95/7g19/7ff7ffffffd57fffffffff7efffffffff7fffffffefcf",
  "fdg23/7ffffffdg28/ddfffcg12/7dfcff5ffdffffffff7effffdffffdf7fff7dffcfffffdg32/4ffcffff",
  "fef65cg27/77ffeff7g23/effef6g12/effefeg12/7fffffefefffefffffefeefeg13/cfffcffffffff77f",
  "7fdfdfffffdg19/5fef7g40/cffdfffffffff7f6feeg131/dg11/77ff7dfeg15/cdfff6ffff7eefffedfdf",
  "f7dffffffffeg26/7ff7ffffffffdcg11/cfffeg15/cg16/dg17/dffdfffffffffefeg19/cfffdfffeffff",
  "fdg14/dfcg14/77ffdg14/dfffff6fffffeff6ffffcdfddfdffffff7feg18/cfcfff5ff4ffdfeefeg13/dc",
  "g15/7dfcff75f7g16/dffffffefeffeeffffdfff6ff6feg32/ccg19/cg11/7fffffff7g21/7f7fef7f7fff",
  "7g31/efffffffefffffef6fffffffeg19/7f7fffffff7f7g21/7fff6f7fff7g11/eg19/eg13/7f7fffffff",
  "effffdfdffdfffffffff7f77dffffd55dg16/dffdf7feffd75fffffffff6g17/5g11/4ff7ffdfdcfffffff",
  "ff6f6g23/dg37/dg39/dg39/dg18/7g17/7g34/dfffdg19/7g505/cg26/effff6g48/effef6g132/"]

/-- Packed bitset 53 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask53 : Nat := sunMask% [
  "fcfffdfffffffff7fffffdfffdg11/efffdcffff5eeg34/dg35/dfcg18/effffdg11/7fffeg13/eg12/6g2",
  "0/dffffffffeffdg11/eg258/7fff7fffeffd5g11/efffeg13/efcg33/dg28/dcfffcg18/dffdfffffffff",
  "efffedffffdf7fff7ddfdf7g35/7cffdf6e7fff7dcg27/7fffeg26/e6fef6feeeg13/6g18/e7efffeffff6",
  "eeeg16/cfffdfffffffff7f7fffffffffdg19/5fef6g40/5ff5fffffffcf6f7fe7g130/edg12/7f7fffcg1",
  "5/edffffffff7fefffff77ff7fffffffffeg29/5f7fffffffcg15/eg35/cg17/dg11/eg23/dfffefcg18/d",
  "fcg18/cg20/efffffeff6g17/7g14/dfffffcfffffdff6ffdffcg16/dg22/5f7g13/eg14/eeffffffffeff",
  "efeg19/7fff7ffffffe5ccg19/cg11/7fffffff7g21/7f7fffef7fffdg11/7g19/efffffffef5f7fef7fff",
  "ffffeg17/7f7f7fffffff7f7g21/7fff6f7fff7fffffffff7f6g31/6f7f7fffffff6f7ffdfdg12/7ffffff",
  "ffddd5g16/dffffff6ffdf7fffffffffeff6g20/cccfffdff7ffccfdfffffffffef7g101/dfdg31/7g24/7",
  "g17/7g34/dg11/5g11/7g505/cfffff5g13/effffffeffff7g41/7ffffffeffff7g12/dg23/d5g10/dffff",
  "dfffffff7ffffddg28/dg11/dffffdfffff7ddg10/"]

/-- Packed bitset 54 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask54 : Nat := sunMask% [
  "fcg15/7fffffffdg25/7f7g187/dg23/dg11/dg53/7fff7g11/7fdfffffffffeg145/dg11/efffffffffdf",
  "ffefeg37/dfffdffffffffeeg15/cg19/dfffffdfffffffffefffffffffdfffff7fffffffffdg31/7fcfdf",
  "ffffef7fcg27/7g33/ef6g13/7fefeg19/7effffeffffffeeg13/efcg13/7f7fffffffffdg19/5fff6g11/",
  "dg28/eff5fffffffff6f7feg132/dg11/7g22/cdffffffff7fffffeg55/cg31/dg16/dg30/efeg33/dg16/",
  "cg14/7fffdg16/5g12/6f6ffffffffdffffff7f7g20/cffffff5ffffeeg15/dcg18/dfffdg18/cg17/dfff",
  "f7feg21/6g12/c4g29/7f7g29/7fff6f6g37/efff5fef7fffff6f7fffffffefeg17/7f7g35/6g13/7f7g21",
  "/eg13/7f7fffffffeffffffcg12/7f7fffffffd5g17/cffdfffef7g13/7fff7g19/eeffffcf7g15/6f6g23",
  "/dg119/dg45/7g23/dfffffff5g15/7f7g503/dg31/6g41/7g11/7g132/"]

/-- Packed bitset 55 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask55 : Nat := sunMask% [
  "fcg23/dg11/cfffffffffdg17/7g51/7ffffeg23/57g10/7g30/6g29/7fffffeg196/7g74/7fffefffdg11",
  "/eg13/efeg11/5fffffffffdfdg13/dfffdfffffffeeeg15/cg21/eg13/6g15/6fffffff7fdg11/dfdg17/",
  "7fcfdf7f7fff7fcg27/7fffffeg27/ef6fffffff77ffff7fffeg19/7effffefff6feeefffffffff6fffffc",
  "g13/7f7fffffffffdfffffffffdfffffffffdfff6g11/dfdfffffffdg13/dffff7ff5fffffffef6f7feg13",
  "1/edg12/7f7fffefffddg10/cdg14/efffffff775fffffefffdg13/dfffffffffdf7f7fffffffcdg80/eg2",
  "3/dfffffffffdg16/cg18/eg22/effffffefeffffffffdffffff7g29/7fcfffcg15/ddg18/efff5f7g34/d",
  "ffff7fefffdfdg11/dfff7fffffdf5fff7c4g11/eg17/7f7fffffef7g37/7f5g11/dg13/efffffef7f5f6f",
  "6f7fffffffefeg15/7f7f7g35/7g13/7f7f6g31/6f7f7fffffffeffffffdg22/dg18/cffffff6g11/7ffff",
  "f6g17/dfffeeffffcf7fffffffffcdffffef6g79/dg55/7fffffffeg39/7fffff7fffffffdg15/dfffffff",
  "dfff7g11/7g505/efffff7g35/7g11/dg23/7feg43/5g11/5g63/df7fff7fdg10/"]

/-- Packed bitset 56 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask56 : Nat := sunMask% [
  "fcefcfffffdfff7fe7feff7ffcffcg32/dff77fffff7feg38/5g143/6ef7fffffcfdcffffffffdff5g17/e",
  "g11/7ffefffffefffefffffff6ff76fefddfffff77fffffffeffeeg34/7ffff7g12/7g10/7g30/7g22/7ff",
  "feffeffffcddfffffefeg11/efefffefeeffffecdfffeeeg10/dffffeeffffdfdg27/ccefffffffeffeffd",
  "fffffffcfdfffffff7fffffdfdfffffefefdfffffffefcfffffef7fefff5fdg11/dfffffffeg11/6fffcff",
  "fffef6g31/eg11/6ef66g15/e66fffffff7ff7ff7fefefefffffffffeffffffffef6ff7ff7ffffefeffff7",
  "ff7ffeefcfffffffefffff6f7fef7fffcf5ffff76f6fffffffffef4fff6f6fef6fffff5f7fffffffcfcfff",
  "efefefffffffeeff6fffffffff6f6feg132/cg13/7ef6ff7ffefffff6fff6fcdfffffeff6fffffeffff7ff",
  "5dff7fffffffcdffdfefffeg13/5ff5ffffffffcdfdff6ffffffffdffffedffffefefff77fffffffff6f6f",
  "ff5f5fffdeceffff6fff7f7g10/67effdfffffffeg11/6efffefffff5dfffdg11/cfeg11/e6g17/7ffdfff",
  "ffffefffffe6ffefefffdg29/eff6g10/e6g13/cdfcfffffdffffeeff6f77fffffdffffeeffffecfffd64f",
  "fffeeff6f66fffd55ff7f66fffdcfffefefffffffff7fffff4f65ffffccg17/cg10/777f6ffffffffeg17/",
  "76fff666f7f6fffff7f7ffffeefffefdg17/6f4f65fffff46fffffffef7eg16/7f7feffffffffeg10/7g15",
  "/7g11/7ffeg11/effffffffeffeefffffffff7e7fffffffeffeeffcffffffcfdfffef7fffffffcfffff7g1",
  "2/eef7fffffff6fefff7fff7f7fff7fffffffeg11/eeffff4g17/6feffffffdffffcdffffffeg15/eg13/e",
  "fffffffffeg11/efefffffffffeg25/eg21/cdffffeeef6g13/6fffff7cffff66efffffff6f7fff5ff5ff7",
  "ff6ffefcfdfeffeg11/eef4f45fffffcefffffff6f6eg10/eddff7f76fffffffdf7fffffffffe766g10/77",
  "ffffefff7f7f7f7f777fffffffefefeg13/cfffffff66efffffffffefeg369/cddfffffeg21/eg13/6g10/",
  "d7fffef6fffcg19/6fffffffffefeffffdg127/"]

/-- Packed bitset 57 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask57 : Nat := sunMask% [
  "fdeg11/7ff7fefffffcg45/7g193/dg11/dg203/eg17/eg11/efefffeg13/eg23/dfdg27/cfffffffffeff",
  "fffdg23/dfdfffffffffdfffffffffdg13/dfdg11/dg23/dfffffff7g133/cg13/7f7fefffffcfdffff7ff",
  "7g11/5fffffffefffffffdg11/dg16/eg12/7f7g134/cg16/efffffefffff6fff7fcdfffffeff7g13/dg48",
  "/dffff6g19/eg16/6fffff5fffffdeg10/7g12/7g29/efffff5ffffdg11/cg14/7g17/7g17/7ffefffffdg",
  "29/eg14/7g13/dg65/7g23/7g47/eg31/6fff7f6g17/efdg19/dfeg15/ef7g17/7f7g21/7g15/7g49/7f7f",
  "ffffffeffffffcg14/7fffffffefffff7g12/eefffffffff6feg21/eg17/5g17/6feg35/eg23/eg11/eg11",
  "/eg77/7g17/7fffdfffff7fffffffdfdg19/5fdg34/7ff7fffffffdg11/e7g40/eg17/cg421/eg13/7g17/",
  "7fffdg164/"]

/-- Packed bitset 58 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask58 : Nat := sunMask% [
  "fdeg11/7ff7fefffffcg39/7fffff7feg183/efffffffdg11/dg45/eg11/6g11/7g11/eg137/efeg17/eff",
  "fffffffdfffefeg21/dfdg27/efeg13/dg23/dfdfffffffffdfffffffffcfffffefffffff7fdg11/dfffff",
  "ffeg11/efffdfffffef6g133/cg13/7f7fefffffcfdg19/4fff6g11/5f7fffffffcfcfffffefeffffffffe",
  "ff6fffffffff6f6feg132/cg14/efefffffeg11/cdfffffeff6fffffefffffff7g11/cfffffeg17/7g11/c",
  "dffff6g42/5fffffdffeg21/6feg23/efffffffff5ffffdg11/cg14/6g35/6ffffffffdg29/eff7g11/6g1",
  "3/cdg16/eg24/dg17/dffff7f6fffffcfffefefffffffff7g13/cg29/7f7g29/6fff6f6fffffffff7f7fff",
  "ffefffefdg17/6f6f7fffffff6fffffffef7g17/7f7feg47/7g27/efffffffff7f7fffffffeffffffcg14/",
  "7fffffffcg18/eg16/7fff7f7fff7fffffffeg12/effff4g17/6g21/eg29/eg21/efefffffffffeg25/eg7",
  "3/7fffff7fffffffdfdg19/5f5g17/7g16/7ff6g19/e7g22/7fff7g13/efffeg13/cfffffffffeg11/eg41",
  "3/6g11/7fffff6fffdg19/6g11/eg132/"]

/-- Packed bitset 59 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask59 : Nat := sunMask% [
  "fcg23/dffdffef65ffcff4g10/eg12/75g10/eg35/5ffeffeg122/cffeffffffff7f76efffffefdfdfffff",
  "ffffcff6g28/77fffffedfefffefffffff6ff76fefffff7f777fffffffef7eg28/7ffff7g18/7g10/77g30",
  "/7g11/7fffff7ffff7g16/eff6g10/dffeecfcfeffeg10/eeeg10/75fffe6ffffdfdg10/7fffff5dffffff",
  "feeeeg14/ceg11/6ffffffffefdfdfffc6ff6f67g12/ef6fffffff7fdg11/dfdfefefefffdfffffff7fffd",
  "fff6fef7fcg27/6fffffef77ffff6ef76g15/e66fffffff77ffff7fefefefffffffeeefffffff7ef6ffe7f",
  "7g11/7ff6ffeefcfecg10/767fffffefdfddffceedefcff4g10/66fffffffff75f5fff76ffcfceffefeeef",
  "ff57ffc6f54ff77fffef647fcff7ffefefeg122/ccg10/6776fffffffddffff4f4f4fcdf5g12/efffffff7",
  "555dfffefffcdefdfefefefff57ffffffff5575ffffffffcdfdg10/dcg18/effffffff445cff5f5g10/66e",
  "g16/6effdeefffffeeffff7fffff4cff557ffff5dfffdg11/cdeg11/66fffffeffffffff6777ff5g12/666",
  "ffffffff5f7ffff777g20/6fffff55fffffce7ffff7ffff7fffdcccg10/77ffffffffdffdff6447g17/eff",
  "fffffff5f5ff7f66ffcfceffefefffffdfff6ff5ff475dg14/efeeffffedg10/777fffffef7f7g35/7f5ff",
  "fffffefffdg13/efff4f6f75ff7f757fffffff6feg15/7f766g15/776g16/67g13/7f76ffffffffeffeeff",
  "f77ffffffff7f77ff6f777ffff7ffeffeefecg10/7e7f7fffffff55g10/6g13/6f7fffffff7f7f5f7f6f7f",
  "ffffffefffffff5fffeeffff457fffffffffcdffff6fffffffddg28/ddg40/dfdg16/ddg40/eg14/7f6fff",
  "fffdg20/7ff5ff7ff6ffffceg10/57ffdffcffdf55ff7ff4ffffffff7f6eg484/deg11/6efffffffff7dg2",
  "4/6fffffffff757fff666fffceg11/7fffffc6g10/e7g14/cfcfffffffffef6ffffffff5dfdff5df54f5ff",
  "dg11/efffffffffdfdffffffeg11/efffffff5effcfffffff7efe7fddfdfffffff"]

/-- Packed bitset 60 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask60 : Nat := sunMask% [
  "fcg23/dg39/7g189/7fefffffffdfdfffffffffdg31/7g25/efffffffff7f7fffffffff7g139/eg19/eg13",
  "/efeg21/dfdg17/dfffffffffeg15/cg23/dfdg25/efffffff7fdg11/dfdg21/dfffffef7fcg27/6g33/ef",
  "6fffffff7fffff7fefefeg18/effffeg17/7fffefcg13/7f7fffffffdfdg23/6g11/5f7fffffffcfcg15/c",
  "effcfffffffff6f7feg132/cg11/7ffeg19/cdg14/efffffff7g11/cg23/5g11/cdg47/5g32/eg23/efff7",
  "fffff5ffffdg11/cg14/6g20/5g12/6f6ffffffffdffffff7f7g20/effffff5fffffcf7fffffffff7fffdd",
  "g59/dffff7f6fffffcg21/4f7g35/7f7g45/7f7g11/dg17/cf6f7fffff7f7fffffffefeg17/7f7g35/7g13",
  "/7f7g35/7f7fffffffefffeffcg14/7fffffffdg35/7fff7f7fff7g19/eeffff4g17/6g185/7fffff7ffff",
  "fffcg15/dfffffff5g15/7f7g509/7g25/6fffffffff7f7fffef6fffcg19/eg11/7g132/"]

/-- Packed bitset 61 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask61 : Nat := sunMask% [
  "g25/dg11/cg27/7g49/eg306/7g74/7g19/eg13/efeg11/5g29/dfffffffeeeg37/eg13/6g15/6fffffff7",
  "g15/dg25/7fff7fcg27/6fffffeg27/ef6fffffff77ffff7fefefeg18/effffe7g16/6g19/7f7fffffffff",
  "dfffffffffdg13/6g10/75f5fffffffcfcg11/5fffffffdff7ffffef6f7feg145/7f6fffffffddg10/cg23",
  "/775fffffefffcg13/5fffffffffd57fffffffffcdg60/6feg17/eg23/dff55fffff5ffffdg26/efffffeg",
  "27/efeg44/dffffffeg76/5ffffffefffffcg11/dg10/75g17/eg17/7f7fffffef7g37/7f5g11/dg17/dfe",
  "f7g15/6feg15/7f7f6g35/7g13/7f7g33/6f7f7fffffffeg29/5g25/6f7fffffff7f7f7f7f6f7g15/7ffff",
  "effffc57fffffffffcdffffeg79/dfdg103/7fffff7fffffffcg11/5g11/5fff7g11/7f6g509/7g25/efff",
  "ffffff7fffff7fffffdg69/dg11/dg65/7fff7fdg10/"]

/-- Packed bitset 62 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask62 : Nat := sunMask% [
  "g25/dffdffffffffcg27/7g10/eg35/5ffeffeg138/efffffffdfdg12/6g28/77g26/efffffff7g11/7eg2",
  "8/7ffff7g29/7g54/7g19/eg15/dfffeffeg28/eg24/ddfffffffffeg45/d6ffff7g23/7g15/dg31/dg27/",
  "efffffff77ffff7ef76g31/7fefefeg23/e7f7g11/7ff6ffeg26/dfddffcefdefcff5g21/75fffff77ffcf",
  "cg16/efddff7g10/dff7ffefeg139/eg13/7f5f7feg23/755fffffefffefefdg32/dg41/575dg34/7effde",
  "eg17/ddff55fffff5ffffdg41/eg65/dg49/dfff4dg28/5fdffff67ffffceg21/77dg44/7f7g35/7f7ffff",
  "fffefffdg17/dfeffdg32/7g20/77g31/7ff7g28/77g11/7ffeffeg14/7g11/5g11/6g23/7fff7f7fef7g2",
  "0/effffc5g10/ddffffeg38/dg40/dfdg73/7f7ffffffdg20/7ffdff7ff7ffffceg17/dffff55g14/7f6eg",
  "498/efffffffff7dg34/7dffff7fffffdeg17/dg56/5df5ffdg24/dg46/ddfdfffffff"]

/-- Packed bitset 63 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask63 : Nat := sunMask% [
  "feaafffccccdf7f3b7ff2667f51f95f4f417f44f45fc4f45f4332ffffffff54d45fff215fccccdfffffff4",
  "0005f41005fd321ff40045fc0f05f6362ff666effc888cf7fb3fff2627f51155fff41ff50ffcfc0ff5f533",
  "35fffffff45344f4f214ffeaaefffffff40104f5f005fc1404f53d15fffffff6222ff6262ffccfecffffff",
  "ff2666fd9d9df4f414f44f44f44f05g13/4454ff5f715fdcd8cg13/62627fc3f44f40505fd0f04f6f72ff6",
  "2afffc8cfcf7fbf7ff2ef6f559f5f4fffcf6fff6f40ffdf53bf5fffffff449f4f5fafffc88fcfffffff428",
  "f6ff0afdfffffff408f5fc4ff4f66afff6f22ffcff8cf7f337ff26f7f5b115f7f535febfacfffffff43624",
  "fffffffc6144fff214fca88cfffffff5311df4280dfe3a26fca88dfc3f04fffffff72f6ffc898cfff337ff",
  "2776fffffff4fdfff62f26f48f05f6bf24fffffff4414cfff314fca98cfffffff40144f79115fc1105f5f1",
  "25fc0f05fffffff62afffeaaaef7f3f7ff6f26f733b7f6ff76fffffff62f37f672f6fffffff663e6f6fa36",
  "feaafefffffff6f226f6622ffe3226f62227ff3f37f6226ff622fffca8adf7f337ff2627fff99dfcfc9df4",
  "0f05f68f05f63227fffffffcc9fdf4f25ffc888ffffffff4042ff40005fe3a27f40005fd4f65f676eg122/",
  "626fffc8cfcfff7f7ff2ff6f595f5fffffff40ffff50ff7f4b6f4fffffff555f5f4f6f4fc8cfcfffffff40",
  "5f4f484fdfd15f5f405f5fc0ff4fffffffef66ffcac8cffffbfffb737ff3f95f4f434f42f84f52f05fe366",
  "4fffffff46564f4ff14fcac8cfffffff42404f4ff05ff3404f6644ffcaf04f6666ff62f2ffc88acf7f33ff",
  "f262ff51ffdf4f43df50f2cf40f2df4322cfffffff55f7ff5f33dfd8facfffffff4006cfffffffc122cf40",
  "02dffcf6cf6f32fff32afff8facffffffff2626ff111dfff434ff8facffffffff3f24ffffffff4f44fff21",
  "6ff88ccffffffff2014fff555ff10ccff44c5ffff04ffaaaff6b6affffffff7f3b7ff76a6f71195f6f594f",
  "63fa6f61fc5f677ecfffffff651c4f7f3d7fe98ccfffffffe988cf61285fefccdffffffff1f95f63aaff6a",
  "f2ffc888cf7f737fffffff5f115f4f414ff8f64fffffff4f224g13/4f234fd999dfffffff4af04fffffffc",
  "9044f6a237fddf1df6a22ff63e2fff8c8fffffffff2f2ff5951ffffffff4ff0ff40f9ff4362ffffffff665",
  "6ff4f61ffcaccffffffff5f51ff4840ffc14fff4252ffc0f1ff6f63fffbbbg10/bbffffffffdb9bdfdfd9d",
  "fddf9dffff9dfdbbbdfffffffffbffffffddfdf99dfffffffddb9dffddddfd999dfdf9bdfd9f9dffbbbfff",
  "fffffcaf8ff7fb3fff2e3ff55d5ff4fc1ff42f0ff40f0ff4fa2ffffffff4494ff4fa1ffe888ffffffff4f8",
  "0ff4080ffe180ff6080ffccf8ff66a2ff6e66ffcdcccfff3f7ffa627f7b3b7fff49fff8f04f6ef27f4b624",
  "g13/4f216fcfb8cfffffffc8c8cf49025fc988cfc8c8dfeff26ffa26ff622fffeaafff7f3f7fff6f6f511f",
  "5f4f5f4f44ff4f40ff5fff2f6fffffff441f4fffffffc88fcfffffff511f7f400f7fc10f4f604f5fe3ff7f",
  "f2ffff6f32ffcf88cfff337fff626f5f115f6f614f4ff84f4ff0ff4ff24fffffff4f14ff4f2f5fdf99dfff",
  "ffffcff8ff4f007fff444f4f185fdff15f6f22ff6a2ffff99fdf7f3f7ff26f6ff75f5f6f4f4fefffcf71ff",
  "5f73ff4fffffff661f6f6f2fcfe88fcfffffffe04f4fe04f5fe10f4f600f5fe0ffff623fff6676ffd89cef",
  "7f33fff2faef5555ffffffff40f0ef40f0ff6332efffffff4414ff4f77efc998ffffffff5311ff4f10ffc1",
  "f9efc010ffc0f0ef6632fffaf2ffffffff7ff3fffafaef55f37f5ff54f50f0ffd8f8df53f24fffffffdcfc",
  "efdff9cffafbefffffff51f04fffffffdbffcf50f05fd8f8cf72fff"]

/-- Packed bitset 64 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask64 : Nat := sunMask% [
  "feaafffccccdf7f337ff2627f51f15f4f417f44f45f44f45f4332ffffffff54145fff215fccccdfffffff4",
  "0005f41005fd321ff40005fc0f05f6322ff6666ffc888cf7f337ff2627f51115fff41ff50ff4f40ff5f533",
  "35fffffff45344f4f214ffaaaefffffff40104f5f005fc1004f53115fffffff6222ff6262ffccfecffffff",
  "ff2626fd9d9df4f414f44f44f40f05g13/4454ff5f715fd8d8cg13/62627fc3f04f40505fd0f04f6f72ff6",
  "2afffc88fcf7fbf7ff2ef6f519f5f4fff4f4fff6f40ff5f53bf5fffffff449f4f5fafffc88fcfffffff428",
  "f6ff0af5fffffff408f5fc4ff4f62afff6f22ffcff8cf7f337ff26f7f53115f5f535fcbfacfffffff43224",
  "fffffff46144fff214fca88cfffffff53115f42005fe3226fca88dfc3f04fffffff72f2ffc898cfff337ff",
  "2736fffffff4f5fff62f26f40f05f43f24fffffff44144fff314fca98cfffffff40104f51115fc1105f5f1",
  "25fc0f05fffffff622fffeaaaef7f3f7ff2f26f73337f6ff36fffffff62f37f632f6fffffff66366f6f236",
  "feaafefffffff6f226f6222ffe3226f62227ff3f37f6222ff622fffca8adf7f337ff2627fdf99dfcfc9df4",
  "0f05f40f05f43227fffffffcc9fdf4f21ffc888ffffffff4002ff40005fe3227f40005fd4f65f6766g122/",
  "626fffc8cfcf7f7f7ff2ff6f515f5fffffff40ffff50ff7f436f4fffffff555f5f4f6f4fc8cfcfffffff40",
  "5f4f404f5fd15f5f405f5fc0ff4fffffff6f66ffcac8cffffbfff3737ff3f15f4f434f42f04f52f05f4362",
  "4fffffff46564f4ff14fcac8cfffffff42404f4ff05ff3404f6644ffc2f04f6666ff62f2ffc88acf7f33ff",
  "f262ff51ffdf4f43df50f2cf40f2df4322cfffffff55f7ff5f33dfd8facfffffff4002cfffffffc122cf40",
  "02dff4f6cf6f32fff322fff8facffffffff2626ff1115fff434ff8facffffffff3f24ffffffff4f44fff21",
  "6ff888cffffffff2014fff555ff1004ff4445ffff04ffaaaff632affffffff7f3b7ff36a6f71195f6f594f",
  "63fa6f61f85f677e4fffffff651c4f7f397fe988cfffffffe988cf61285fefccdffffffff1f95f632aff6a",
  "f2ffc888cf7f337fffffff5f115f4f414ff8f24fffffff4b224g13/4f234fd999dfffffff4af04fffffffc",
  "9004f6a237fd9f15f6a22ff6362fff8c8fffffffff2f2ff5151ffffffff4ff0ff40f1ff4362ffffffff465",
  "6ff4f61ffcac8ffffffff5f51ff4040ffc14fff4252ffc0f1ff6f63fffbbbg10/bbffffffffdb9bdfdfd9d",
  "fd9f9dfdff9dfdbbbdfffffffffbffffffddfdf99dfffffffd9b9dfdddddfd999dfdf9bdfd9f9dffbbbfff",
  "fffffcaf8ff7fb3fff2e3ff55d5ff4fc1ff42f0ff40f0ff4fa2ffffffff4494ff4fa1ffc888ffffffff4f8",
  "0ff4080ffe180ff6080ffc8f8ff62a2ff6e66ffcdcccfff3f7ffa627f7b337fff41fff8f04f6af27f4b224",
  "g13/4f216fcfb8cfffffffc888cf49025fc988cfc888dfeff26ffa22ff622fffeaafff7f3f7fff6f6f511f",
  "5f4f5f4f40ff4f40ff5fff2f6fffffff441f4fffffffc88fcfffffff511f7f400f7fc10f4f600f5fe3ff7f",
  "f2ffff6f32ffcf88cf7f337fff626f5f115f4f614f4ff04f4ff0ff4ff24fffffff4f14ff4f2f5fdf99dfff",
  "ffffcff8ff4f007fff444f4f105fdff15f6f22ff622ffff99fdf7f3f7ff26f6f775f5f6f4f4fefffcf71ff",
  "5f73ff4fffffff661f6f6f2f4fe88fcfffffff600f4f600f5fe10f4f600f5fe0ffff623fff6676ffd898ef",
  "7f33fff272ef5555ffffffff40f0ef40f0ff4332efffffff4414ff4f77efc998ffffffff5311ff4f10ffc1",
  "f1ef4010ffc0f0ef6232fff2f2ffffffff7ff37ffafaef51f37f5ff14f50f0ffd8f8df53f24fffffffdcfc",
  "efdff9cffafbefffffff51f04fffffffdbffcf50f05fd8f8cf72fff"]

/-- Packed bitset 65 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask65 : Nat := sunMask% [
  "feg13/7f7fffffffdg11/cfff5fcfff5fef7g21/dfffdg13/cfff5fdf7fffff6f5fcfffffef7ffff6eg17/",
  "effff57g10/5fffffcffffff7g17/eg16/67g11/7g16/6g124/77g22/77g10/7fff7f55ffdf7g17/7g24/d",
  "ffdfffffff5dff5ff5fffff7g20/7fffefffdg11/efffcfffffffefefeg19/dfffdffffffff77fffc6ffdf",
  "efff6fceefdg14/6g12/7f7fffffeg14/6ff6fffffdfffffeg23/dffffffff67f6ffdff7fff7f7fff7f7ff",
  "4g22/7f7f7fffffeff77g21/6f6feg13/7fff6g15/6f7f7effffef7f6g13/e67fff6f6g11/7f7g19/57ffd",
  "f6fff5fff6g15/7f6fffddg11/76fff45ff5fefff7f4f6f5fd5ffff677g123/66eg11/7f7fffffffddg10/",
  "44ffff56ff7fefeg17/efffdg13/7f7f4fffffdf7f7f4c7fffccg12/eg34/effcffeffdfffefeg17/eg17/",
  "efffffdfffffcg19/e6g10/7f7fffffeffff5g16/44ffff6f6g15/7f7fffddg11/66g11/7fffdfefffffff",
  "ff7f7g28/d7g10/effcg11/eg15/ef6fffffdffffffff66f6fffff5fff7fcffc6g10/effff6fefffffffff",
  "7fff7fffefef7g11/7fff7f6fff5f7fffeg13/7fff7fffffdfffffffffefefefffffefffdg13/effffffeg",
  "10/7f7f7fffffff7f7g10/eff7fffffff6fffeg13/7f7f6g14/eff6fffffffff7f6f6f7f7fffffff6e7fff",
  "f7g22/dd7fffffffffcfffffc4ffffef6g17/6g21/ccffffcf7fffceffffc4ffffef7g39/dg57/dfdfffdf",
  "ffffffdg23/7fffffffeg15/57ffff54ffff7feg15/7feffffdg16/d4g10/7cfffffcffff7g245/7g13/7f",
  "ffffefff5g11/7g11/7g17/7f6g29/7fffdfffffdfffff7f7g125/7g11/7fffffffefff7g13/eg45/7g55/",
  "ef5g11/5fffffdfffdf7g21/eg17/6g11/df7fff7fdg10/"]

/-- Packed bitset 66 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask66 : Nat := sunMask% [
  "g25/dg11/cfff5fffffdfeg23/dfffdg13/dfff5g19/eg25/effffdg17/dg24/eg207/7fff7fffffff7g53",
  "/7fff7g29/7fffffffdg11/efffeg31/dg17/dfffffffff6g59/6fffffdg29/dg14/dff7g11/7ffdg58/6f",
  "efeg17/6g19/7fffffffff6g19/7f7g11/7f7g19/5fffdfffffdfff7g21/ddg17/dff5fffffff5f7f7ffff",
  "fff7g125/6g15/7fffffffddg10/4dg10/eg23/dg27/7fffffffcdg50/cg29/eg23/dfffffcg33/7fffffe",
  "ffffdg24/6g17/7g17/eg11/7fffffeg41/7g13/dg29/7g23/dfffffdffd7g15/7g11/7fff7fffefff7g11",
  "/7fff7fffffff7fffeg17/7fffffdfffffffffefffefffffffffdg13/eg19/7f7fffffff7f7g21/6fffeg1",
  "5/7f6g29/efef7f7fffffff6f7g39/eg13/7g17/6g21/cdg10/cfffffcdffffef7g39/dg63/dfffffffdg2",
  "3/7g60/dg16/ddg17/dffff7g245/7g13/7fffffefff5g11/7g11/7g19/6g29/7fffdfffffdfffffff7g12",
  "5/7g37/eg103/5g11/dg11/7g21/eg29/dfffff7fdg10/"]

/-- Packed bitset 67 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask67 : Nat := sunMask% [
  "g25/dg11/cfff5fffff5feg23/dfffdg13/dfffdg11/7fdfffffeg30/dg11/dfffffdg24/eg207/7fff7ff",
  "fffdf7g53/5fff7g29/7fffffffdg11/efffeg31/dg17/cg11/dg33/7g23/6g35/dg14/dg12/7f7ffdg58/",
  "6fefeg37/7g43/7f7g29/5fff7g22/dg17/dff5fffffffff7f7ffdffffff7g313/eg23/dg45/effffdg24/",
  "eg21/ddg12/eg15/dfeg147/7fff7fffefff7g11/7fff7fffff5g23/7fffffdg13/eg23/eg19/7f7ffffff",
  "fff7g25/eg17/6g33/7f7fffffff6g31/7fffffffffeg13/7g17/eg21/cdg16/cdffffef7g111/dg23/7g3",
  "0/dffff7g24/dg16/ddg17/dffff7g259/7fffffefffdg23/7g19/eg33/dg13/7g137/7g25/eg103/5g21/",
  "df7g21/eg35/7g12/"]

/-- Packed bitset 68 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask68 : Nat := sunMask% [
  "g25/dg11/cg35/dfffdg17/5g19/ef7g28/dg42/eg17/7g11/7g165/7g11/7g65/7fff7g29/7fffefffdg1",
  "1/eg13/efeg41/dfffffffefeg37/eg29/eg23/dg14/dg14/7ffdg22/7fff7fffffeg27/efeg13/7fff6g2",
  "5/efff6g13/eg19/7f7g19/dg13/6g21/ddg12/6ffffdff5fffff7fcf6f7fffffffeg139/7f7fffffffddg",
  "10/cg31/efffdg13/7fffffffffdf7f7fffffffcdg60/efeg17/eg23/dg45/effffdg24/eg35/eg17/eg15",
  "1/7fffffef7g51/dfffffffffefffffffffefffdg13/eg17/7f7f7fffffffff7g39/7fff6g29/ef6f7f7ff",
  "fffffeg29/dg11/eg13/6g17/eg27/cf7fffffffffcdffffef7g39/dg71/dg23/7fffffffeg15/5g54/dg1",
  "0/7dfffffdffff7g259/7fffffefff5g43/eg29/7fffdg13/7g149/7g117/5g11/5g33/eg29/df7fff7fdg",
  "10/"]

/-- Packed bitset 69 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask69 : Nat := sunMask% [
  "g25/dg11/cfff5g31/dfffdg17/5g11/5fdfffffeg30/5g42/eg46/7g160/7fff7g61/5dff5ff5fffff7g2",
  "0/7fffffffdg11/efffcg53/dfffffffeg39/eg17/eg35/dg11/7ffdg14/7ff5g32/eg27/eg15/7g21/7g2",
  "5/eg19/7f7g33/6g22/dg12/6ffff5ff5fffffffff6f5ff5fffff77g293/eg19/eg23/dg45/effffdg24/e",
  "g22/dg12/eg15/dg153/7fffefef7g11/7fff7g35/dg37/eg19/7f7fffffffff7g39/7fff6g33/7f7fffff",
  "ffeg41/cg13/7g17/eg39/c5ffffef7g39/dg71/dg23/7g23/5g54/5g17/dffff7g259/7fffffffffdg41/",
  "7g35/dg13/7g137/7fffffffeg121/5g11/7g33/eg17/7g13/7fff7fdg10/"]

/-- Packed bitset 70 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask70 : Nat := sunMask% [
  "fffffffcdffdg14/dffdfffffffcfffdff5ff5fcg23/ddffdg13/cfffdfffffffe5ef5fd7ff5fe7g10/dde",
  "g15/ddg10/dffffffdffff5g17/5feg16/7ffff5g11/57g22/eg13/eg15/eg53/67g24/7fffffffffddg14",
  "/efddffdfffffffefffeff5ffdf5g17/5g19/efeg13/55ef5fe5ff6g23/7fffffffdfffdg11/cfffffffeg",
  "23/dg11/dfffffcfffdg13/cfff4g23/7fffffeg17/eg29/4fffffdg11/6ffdg14/7ff5ff5g13/eg41/6g1",
  "7/7g17/7fef6f6g39/dfff7f7g11/dg17/7fff7g22/dg11/77g17/7f5ff5ff5ff77g249/dg21/dg17/dfef",
  "eg19/cfdfffdfffffffdfffffffffdfffffffefefffcfffcfeg11/cdg12/eg27/dfeg15/dffffffdg10/df",
  "eg15/ddg10/eg137/7fff7fffefefffffdfffffffefffeff5ff5g19/7fff7ffdffdg13/65g17/7ff5fe7g1",
  "0/cdffdfff7f7fffffffdfffdg11/dg25/5fff4fddffdg11/6g15/7f7fddffdf6g12/deg34/7ffffff7g17",
  "/eg21/cg12/77fffc5ffffef7g39/dfffffffffdg23/dg13/dfffffffffdfffffffdfffdfdg17/cfffff7g",
  "23/cffffff5ffff4feg39/c5g12/efffddffff67g132/efffffff7g23/cff5ff5g26/dffdg14/5ff7fffff",
  "fff5ff5ff7ff7g13/efefffff7f7fffefffdfffdfffffffcfffcfffffff4g17/5fef5fdfffdg25/cfffdff",
  "fffffff7g23/eg15/efffeff7ff7f7g17/7feg16/76f6ff7ff7ffffffff76f7fffffff677fffffffffdfff",
  "ff7f7fffffffeg25/6f7g15/5fffeg13/5f7fff4g11/cg41/dg21/df7g21/eg17/6g13/5fff5g12/"]

/-- Packed bitset 71 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask71 : Nat := sunMask% [
  "g11/dg35/5g43/cfffdfffffffffef5fdfffffeg13/eg16/dg17/dg24/eg214/dffdf7g54/dff5ffdg34/d",
  "g65/cg17/dg27/7fffffeg47/cg17/7ffdg14/7ffdg58/7g39/7f7g39/dfff7f7g29/7fff7g53/7f5ffdff",
  "ffff7g313/dg23/dg45/eg81/dg149/7fff7fffefeg23/5g43/eg23/eg19/7f7fffffffdg45/cg17/7g15/",
  "7f7ffdffff6g13/eg41/7g17/eg21/cg17/cdffffeg51/dg23/dg23/dg13/dg23/7g30/dffff7feg39/ddg",
  "17/dffff7g168/dffdg44/dg11/dffdg21/efffff7f7fffefffdg23/7g19/efdg31/efffdfffffffff7g23",
  "/eg27/7g19/eg17/7f7fffff7fffffffff6f7fffffff6f7g17/7fffffffeg27/7g35/7fffcg11/eg41/dg2",
  "1/df7g21/eg48/"]

/-- Packed bitset 72 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask72 : Nat := sunMask% [
  "fffffffcfffdg17/dg14/dff5fdg41/dfffdfffffffedff5fffff5g31/dg23/5g41/5g11/5g159/effdffd",
  "g14/dffdf5g54/defdffdff6g97/eg45/7fffffeg47/cg17/7ffdg14/7ffdg16/eg41/7g39/7f7g45/7g29",
  "/7g383/dg23/dg31/cdg12/eg63/dg17/dg153/7g11/dg17/dg43/6g21/5g13/dfffffffff7fffffffdfff",
  "dg41/cg17/7g17/7fffffdg14/dg60/eg21/cg18/dg56/dg23/dg13/dfffffffffdfffffffdfffdg19/cff",
  "fff7g35/5feg39/cdg12/effffdg138/efffffff7g26/dff5g56/dff5fffff7g13/efefffffff7fffffffd",
  "fffdg19/5g19/efdg31/efffdg33/eg47/eg19/7fffff7fffffffffef7g19/dg77/dfffffdg11/dg41/dg2",
  "1/df7g21/eg31/dfffdg12/"]

/-- Packed bitset 73 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask73 : Nat := sunMask% [
  "g37/cfffdfffffffeg23/dfffdg17/dg11/dfffff5feg30/dg59/7g176/efdg11/efffefffffff7g17/7g3",
  "5/ddffdff5ff7g47/cfffffffeg45/dg17/4g29/eg17/eg29/efffffdg11/6ffdg17/5ff5g55/6g17/7g21",
  "/7g81/7g22/dg11/77g19/dff5ff5ff77g293/eg19/eg23/dg17/eg27/eg29/eg22/dg12/eg15/ddg10/eg",
  "147/eg13/efffeg32/dffdg14/5g22/e7g74/eg17/eg25/eg55/7g17/eg40/5ffffeg107/dfffdg49/dg11",
  "/6feg40/5g17/dffffeg165/cg35/dg29/dg37/dg23/7g17/7g35/dg13/7g23/eg15/efffeg25/7feg16/7",
  "6f6ff7ff7fffffffffeg10/77g25/eg25/eg53/eg41/dg23/7g21/eg17/6g13/dfffdg12/"]

/-- Packed bitset 74 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask74 : Nat := sunMask% [
  "g49/eg79/eg76/7g40/eg13/eg70/7g35/dg58/7g36/deffffdg221/dg17/5g16/eg41/eg17/7g138/7g23",
  "/7g256/dg119/cdg12/eg29/eg51/ddg262/cg17/dg102/dg60/eg40/5g112/dg23/cg41/eg42/5g17/dg1",
  "38/eg135/dg41/7g35/dg37/eg45/7g18/7fffff7g12/eg21/dg59/7g77/dg77/dg16/"]

/-- Packed bitset 75 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask75 : Nat := sunMask% [
  "g21/efffdffdffcf45ffcff4g22/dc5fffffffffeeg17/ddfdf75g11/55feff7g27/dddffffcdg34/effff",
  "ffeg10/dcfffffdfffdddffffdg11/eg23/efeg13/effeg26/7f7ffffffeg20/efffef7f7f7fffff7fff7g",
  "19/7fffffefffdfffffffeg26/5df4fffffffffdfdg17/dffffffff5ff7ffdfffff7g20/7fffefffdff5ff",
  "ffd7ffeffeg10/e6g11/e4fffe7g23/ddfffffffefefffdff55g29/efffffff5fffff7g23/7g15/dg11/5f",
  "fdffffddff5f7fff7fddff5g19/7f7f7fffffef777fff7ff76g25/efffff7fef6fefeg11/7e7fffffffe7f",
  "76g13/67f7g16/777fffefffffddffcfcdffcff4g10/66ffffffffeddfdfff77ffcdceg10/4efffdfddff7",
  "f7ffcf6f7fddf75fe7eg137/7f7fffffef7ddfffffffffeg13/efffffffff755fdfffefffedffdffffffff",
  "f5f5ffffffff57f5f655f7ffdffdg57/66fffffffff7de4ffff76fffceg11/c5ffffddff757ffff5ffffff",
  "dg28/effffdffffeg19/eeg21/dfeg10/eedffffffffdffcfdfffffffffdg143/7fffffef7f7fff6f7f6g2",
  "7/7f4fffffffefffdfffffffffcddfffffdfefdddg31/7f777g10/7ff6ff76ffff6g11/6g14/7f776g16/e",
  "ffffffffef776f6f7f7ffff7ffeg29/5g11/6g13/6fffffffff6f5fff7f6fffcfcg11/7fffffffffc55fff",
  "ffffffddffffeg35/dffdffdffdg34/dfdg31/dg31/efffffffff6fcfff5ffdg20/75ddffffffffefceg10",
  "/ccfffdfdffefd5ff65fffffdfdff6fe7g256/77ffffffff7ff5ff7f7f7ffffdg36/dg21/7d5fff7g11/77",
  "g136/77ffffffefff75g11/cg22/7cffff7fffffdeg17/dfffffdeg34/7ffffffff55f7ff5ff54f5g14/6f",
  "ffffffffdfcefffffeg16/c5g11/cf55ff7fddfdfff7fff"]

/-- Packed bitset 76 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask76 : Nat := sunMask% [
  "g21/efffdffdffffffffcff5g24/7g29/dg16/5ffeg30/dfdg40/eg18/dfffffdfffdfdg201/7g74/7fffe",
  "ffffff5ffffffffeg13/eg13/7fffe7g23/ddfffffffefeg37/eg13/7g23/7g15/dg23/7f7fff7fdg23/7f",
  "ff7fffffeff7g40/7fff6g25/e7f76g13/eg32/dffffffffcff5g10/6g18/7ffdg13/6ffffffddff7f7ffc",
  "f6f7fdff7ffeg139/7f7ffffffffdg10/eg23/777fffffeg17/7g10/57f7f6f7ffffdg60/eg19/eg16/dff",
  "ffffdg16/dg28/eg29/eg22/dg23/dg158/7fffffef7f7g35/7f7g11/dfffffffffedffffffdfeffddg31/",
  "7f7f7g10/7g23/7g14/7ff76g27/777f6fff7ffff7ffeg29/dg11/eg13/6g11/7fffffeg17/7fffffffffc",
  "57fffffffffddffffeg41/dffdg36/dg31/dg31/eg15/5ffdg20/77g31/dfffff5ff7dfffffdffff7g499/",
  "7g11/75g34/7g30/dffffffeg43/5ff7ffffffffdg33/eg29/cf7fff7fdg10/"]

/-- Packed bitset 77 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask77 : Nat := sunMask% [
  "g21/efffdg11/cff7g24/7g29/dg16/75feg30/dfdg40/eg18/dg174/eg38/7ff6g11/dg26/dff7ffdffff",
  "f7g20/7fffeffffff5ffffffffeg14/7g12/7g29/dfffffffefeffffffd5g29/eg53/dg11/5ffdg14/7ffd",
  "ff5g32/77g33/efffff7fffeg17/7g25/eg32/dg11/5g10/7g18/7fffdg12/6ffffdffdfffffffff6f7ffd",
  "ff5ff7g140/7ffffffffdg10/eg23/7g12/dg14/7g13/6ffffffdg74/efffffeg16/ddfffffdg16/dg28/e",
  "ffffdg47/dg12/eg15/dg153/7fffffef7g39/6g11/dg58/77g49/7ff7eg40/7ffeg29/dg11/eg13/7ffff",
  "fffffef7fffffeg17/7g21/ddffffeg41/dffdg68/dg31/eg15/5ffdg20/77g29/dg10/6ffffffdfdff6g2",
  "59/77g11/dg11/dg64/7g11/7g137/77ffffffeg39/7g72/7ffffffff5ff7ffffffff7g14/7g18/eg17/5g",
  "13/5fff7fdg10/"]

/-- Packed bitset 78 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask78 : Nat := sunMask% [
  "g33/67ffeg26/e7g10/eg22/77g11/77feg30/dddffffcdg34/eg17/defffffdg10/dg11/eg270/dffffff",
  "ffeg26/ecg28/ddfffffffefeffffffddg29/efffffffdfffff7g23/7g15/dg11/5g13/7fffffdfffdg31/",
  "77ffff7ff76g31/7fefefeg15/7ffffffff7f7g14/6g31/ddffcfedffcff4g28/77ffdfceg10/4efffffdd",
  "ff7f7ffcfefffdff7dfefeg145/effdg10/eg23/7d5fffffefffedffdfffffffff5f5fffffffff7fffefff",
  "fffdffdg76/7efffceg11/e5ffffddff77fffff5ffffffdg38/eg55/eg175/ef7f7fffff7f6g27/7f4ffff",
  "fffefffdfffffffffefdfffffdg37/7g20/76g31/7ff7eg16/eg10/77ff6ffffffff7ffeg29/5g11/6g23/",
  "6fdfff7feg28/7g10/ddffffeg35/dffdffdffdg34/dfdg31/dg41/6g29/7ffdffffffffefdeg10/deffff",
  "fdffffffff6g11/6g500/7g10/75g34/7cffff7fffffdeg17/dg41/7fffffffff7f7ff5ff5ffdg24/dfeg2",
  "3/eg14/5dffffddfdfffffff"]

/-- Packed bitset 79 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask79 : Nat := sunMask% [
  "g21/eg11/efffeg27/7g33/77g11/77feg30/dfdffffeg35/eg18/dfffffdg46/efeg93/7g25/eg11/eg29",
  "/6g11/dg26/dfffffdg30/effffffdffffffffeg65/efeffffffddg29/eg53/dg11/5g56/77fff7fff6g31",
  "/7fffeg15/7f7ffffffff7g16/eg32/dfffffdfffffdg29/7fffdg12/6ffffffddff7f7ffffeffffdffdg1",
  "49/effdg10/eg23/7g12/dffdg11/5g13/edfffffdffdg71/7ffff7eg16/d7ffffddff777g11/dg28/efff",
  "ffffffeg55/eg175/ef7f7fff6f7f7g27/7f6g11/dg17/dg55/efffeg35/eg31/eg11/eg29/dg11/eg23/e",
  "fffffffefffdg24/7g10/ddffffeg35/dfffffdffdg68/dg41/6g29/7g32/dffffffffeg11/6g269/7ff5g",
  "11/dg36/dg39/7g149/7g66/dg50/55f7ff5ff7eg67/ddffffddfffffffff"]

/-- Packed bitset 80 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask80 : Nat := sunMask% [
  "g21/eeffffffffcfefffcffedg22/eg29/edg11/dffff75feg30/dfdg12/dg46/dfffffdg12/dg33/eg15/",
  "effeg20/7g32/eg15/7g32/efdfffff6fffefefffefffffff77g10/e7g10/dfffdffffffff7ff7g14/dffd",
  "ff5fffff7g146/eg16/eeg22/effffffeffffddg10/d4ffdfdg15/5ff5g37/7ff76g13/7g17/6ff7eg17/6",
  "g58/dfffffdfffffcdffffffff7g18/e7fffdfdfffffffff7effffdfcdffffffffdefdff5ff5ff7g293/7f",
  "7ffffffff67feffeff7effffdfffffffff7fd7ffffcdfffffffefeffffffeef67g24/efffddg10/dg36/dg",
  "12/eg15/ddg10/eg147/effffdff6fffefefffeg19/67g14/dg38/7g28/dffdffdffdeffffedg25/efefeg",
  "16/ddg22/ddfeg41/eg12/7g10/efffffefefffdg36/5ffffeg35/dffffffffddg61/dfffdg43/4ff5ffcf",
  "fcffffffff7ff7ffffffff67feffeffffffffdg15/dfcffffffffeffffffdfcffeg25/eeg10/eg15/7ff7g",
  "17/7g16/efeffffeg17/6eg154/dff7ffffffffddfffffff7ff7g14/7ffffffffddg29/dg33/eg19/eg19/",
  "7fffff6feg16/7ff6g26/7g26/eg16/dffffffff7g17/6ffffffffdg11/dfffffcffffffffeg41/ddffff5",
  "fffeg13/77g20/eg14/7ffcg13/ddffdffdfffff7fff"]

/-- Packed bitset 81 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask81 : Nat := sunMask% [
  "g21/eg15/cfffdg53/dg16/75feg30/dfdg59/dg52/eg121/efdg11/efffefffffff7g11/e7g14/dg26/df",
  "ffff5fffff7g146/eg17/eg29/effffddg10/d4ffdg17/5ff5g55/7g17/7ff7eg17/6g58/dg11/dg28/eff",
  "ffffdfffffffff7efffffffdfffffffffeffff7ff5ff7g305/7fffffff7effffdfffffffff7fd7fffffdg2",
  "0/7g24/effffdg47/dg12/eg15/ddg10/eg147/eg13/efffeg19/67g14/dg38/7g74/eg43/eg65/effffff",
  "feg40/5ffffeg44/ddg61/dg77/67g13/dg15/dg17/dfdffeg272/dg11/dffffffff7ff7g14/7ffffffffd",
  "g186/eg16/dffffffff7g17/7ffffffffdg26/eg41/ddg22/7g21/eg14/7ffcg13/ddg11/7fff"]

/-- Packed bitset 82 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask82 : Nat := sunMask% [
  "g21/eg90/7g148/eg39/7g48/7g58/7g11/e7g41/dfffff5g205/dg11/dfffdg17/dg58/7g17/6ff7g77/d",
  "g40/effffffdg10/eg17/eg315/effffffff7g15/7fdg14/efeg35/effffdg47/dg12/eg15/ddg163/dg32",
  "/6g83/dffdg38/eg20/dg23/dg68/efffffffeg40/5g112/dg65/7ff7ffffffff67g13/dg15/dg17/dfdg2",
  "8/eg27/7ff7g17/7g16/eg24/7g155/dg20/7ff7g14/7ffffffffdg64/eg39/7fffff7g101/7g17/6fffff",
  "fffdg68/ddg22/7g36/7g16/ddg15/"]

/-- Packed bitset 83 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask83 : Nat := sunMask% [
  "g21/eg90/77feg145/eg121/eg11/eg41/dg26/dfffffdfffff7g146/eg47/efffffdg11/4g23/7g37/7ff",
  "f7g31/7g21/7g58/dfffffdfffffdg28/e7g16/efffffffdfffffffffefffffffdg316/7eg14/7fd7fffff",
  "dg45/efffddg47/dg12/eg27/eg147/efffffff6fffffeg23/6g15/dg38/7g38/eg35/eg43/eg41/eg23/e",
  "fffffffefffdg36/dffffeg35/dffffffffdg110/6fffffeg23/7g30/dg10/eg11/eg74/7g197/dff7ffff",
  "ffffdg36/dg185/eg16/dg47/dg14/eg41/ddffff5fffeg50/7ffcg13/ddfffffdfffff7fff"]

/-- Packed bitset 84 in the quad geo5r04pos z certificate. -/
noncomputable def certificateQuadGeo5R04PosZMask84 : Nat := sunMask% [
  "g21/eg90/7g237/7g71/7g23/7g17/dfffff5g169/eg35/dg11/dg62/7ff7g32/6ff7g77/dfffffdfffffd",
  "g35/dg10/eg17/eg318/efffff7g15/7fdg52/efffddg47/dg196/7fffffeg23/67g97/eg26/eg113/eg48",
  "/5g40/dffffffffdg62/dg47/7ff5ffeffeg20/67feg11/dg15/dg49/eg47/7g197/dff7ffffffffdg35/d",
  "g64/eg39/7fffff7g92/dg35/dg11/dg56/ddffff5g54/7g16/ddg15/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R04PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R04PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R04PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R04PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R04PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R04PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R04PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R04PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R04PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R04PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R04PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R04PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R04PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R04PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R04PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R04PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R04PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R04PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R04PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R04PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R04PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R04PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R04PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R04PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R04PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R04PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R04PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R04PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R04PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R04PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R04PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R04PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R04PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R04PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R04PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R04PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R04PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R04PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R04PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R04PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R04PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R04PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R04PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R04PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R04PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R04PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R04PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R04PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R04PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R04PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R04PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R04PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R04PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R04PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R04PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R04PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R04PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R04PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R04PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g2880/"])
private noncomputable def m58 : Nat := (sunMask% ["g2880/"])
private noncomputable def m59 : Nat := certificateQuadGeo5R04PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo5R04PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo5R04PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g2880/"])
private noncomputable def m63 : Nat := certificateQuadGeo5R04PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo5R04PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo5R04PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo5R04PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo5R04PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo5R04PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo5R04PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo5R04PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo5R04PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo5R04PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo5R04PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo5R04PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo5R04PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo5R04PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo5R04PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo5R04PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo5R04PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo5R04PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo5R04PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo5R04PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo5R04PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo5R04PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo5R04PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [76154, 43513, 47244, 76, 42347, 87331, 105840, 63936, 64063, 30305, 18747, 84612, 83710,
    203649, 193255, 47422, 100452, 64369, 35943, 105869, 43832, 142310, 83738, 64078, 18683,
    68855, 69175, 36037, 46480, 100501, 53897, 106063, 53990, 366, 194010, 127494, 200181, 275017,
    111240, 85682, 76521, 127020, 100752, 229655, 48059, 66204, 47959, 131395, 242241, 54312,
    200157, 8470, 176341, 87312, 220030, 198868, 54130, 76835, 92453, 54183, 190430, 78889, 7828,
    161301, 168239, 19357, 54780, 606, 108155, 64945, 183612, 64354, 252822, 193398, 54645,
    139850, 33603, 107805, 193998, 33990, 64926, 19194, 64791, 237220, 88102, 108170, 112903,
    73736, 133214, 19422, 78458, 27717, 141864, 144897, 64735, 911, 48184, 181100, 48368, 79198,
    27767, 69572, 48397, 20302, 189157, 131524, 183842, 26446, 43975, 24402, 41388, 1295, 19705,
    45496, 48240, 88376, 2023, 181560, 2041, 222198, 199288, 242070, 76558, 206653, 77445, 33233,
    9030, 55844, 145262, 269111, 140478, 163748, 9378, 76246, 194851, 79379, 120819, 70929,
    142604, 89118, 84751, 199857, 85916, 140678, 156662, 135643, 41657, 184172, 133220, 176658,
    1628, 37630, 101113, 36892, 2197, 108287, 145272, 83969, 151778, 28404, 240731, 182437, 10227,
    233606, 9251, 200425, 228881, 165469, 83820, 34237, 206627, 46954, 189496, 1649, 204417,
    55580, 55642, 168963, 101651, 20701, 92904, 102764, 112968, 120027, 227034, 155635, 172764,
    44412, 98955, 251112, 33326, 50381, 156380, 3395, 106885, 31921, 87235, 189295, 136029,
    101787, 108322, 77659, 212670, 243171, 102863, 129052, 65936, 58177, 2803, 126046, 187620,
    47064, 129262, 77695, 3786, 26919, 172175, 177213, 222502, 152142, 222536, 142947, 120462,
    94487, 101085, 125793, 149471, 243158, 152229, 12003, 49468, 149284, 77536, 214479, 77388,
    149607, 102131, 75323, 168982, 95095, 210657, 212612, 50744, 156771, 37709, 2543, 93901, 2604,
    12264, 232695, 12279, 163930, 86373, 140281, 20837, 37810, 4129, 190861, 90104, 66823, 228592,
    90151, 57097, 30043, 250207, 110110, 11437, 156992, 44664, 102469, 3762, 89726, 120106, 71277,
    210020, 212259, 195551, 12684, 223539, 84108, 66136, 26538, 65351, 22230, 80254, 226744,
    136766, 232990, 145600, 149573, 220394, 122634, 79885, 92888, 248036, 166462, 161629, 80383,
    98995, 169664, 50314, 209843, 44526, 90035, 136008, 215152, 136802, 184404, 21830, 96863,
    211048, 30496, 57213, 69970, 25550, 97030, 169896, 93138, 149740, 41844, 49728, 211633,
    133860, 58587, 90428, 67187, 22303, 99902, 201122, 145884, 13209, 218462, 194477, 70178,
    170252, 97198, 284312, 220568, 242861, 152460, 170262, 59122, 195975, 128232, 146073, 168669,
    284632, 254685, 288695, 285715, 73846, 250311, 241146, 136946, 13616, 212879, 175563, 234119,
    44966, 288712, 42979, 59452, 201447, 260877, 288725, 143070, 133041, 32059, 175462, 238821,
    137282, 252585, 72977, 59596, 95506, 14076, 141075, 276612, 93436, 254974, 86729, 254616,
    288744, 14192, 75615, 277348, 42033, 32109, 129875, 238891, 207664, 32119, 265685, 129963,
    143174, 223008, 123518, 43450, 222068, 279593, 142031, 97864, 78047, 130050, 88235, 261426,
    22692, 207799, 118632, 249919, 280622, 126744, 22766, 123731, 272825, 272418, 214591, 85338,
    216410, 110246, 283613, 155116, 123783, 170773, 255685, 271853, 5451, 249299, 269246, 272172,
    213099, 189733, 185569, 252380, 30097, 123916, 81753, 103404, 288764, 283092, 218658, 175213,
    218702, 250531, 115995, 198566, 247380, 132363, 264303, 178507]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [227457, 25872, 15094, 143204, 245885, 224353, 208098, 160485, 108759, 288776, 263894, 130628,
    103604, 124139, 285436, 81816, 78119, 67754, 264385, 234266, 185877, 267625, 121467, 217454,
    265596, 202243, 61288, 130735, 288789, 130741, 178760, 61388, 253120, 174103, 213353, 282649,
    39607, 107295, 264558, 153518, 249054, 282658, 281795, 213409, 39654, 153549, 52926, 284835,
    53005, 288813, 209195, 226921, 267499, 182739, 172422, 93538, 262387, 150145, 84468, 288818,
    205892, 85089, 62856, 267433, 268964, 251868, 189686, 84553, 156306, 155322, 241937, 83203,
    105314, 143813, 221811, 100072, 45359, 172579, 255380, 281270, 94261, 107515, 73462, 263550,
    274508, 270920, 264896, 197303, 182833, 179779, 267103, 288845, 143874, 76086, 267441, 276205,
    244421, 63499, 76442, 139453, 83505, 95832, 83522, 99698, 228517, 254514, 187351, 256964,
    286751, 167906, 283397, 284281, 183170, 274069, 265072]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 18330, 18395, 26158, 27153, 47251, 23949, 23935, 204271, 70638, 180267, 134932, 113,
    139872, 42409, 18667, 71523, 7617, 192590, 43586, 45676, 180277, 83672, 180240, 74023, 189637,
    107636, 205217, 24037, 92409, 119877, 188218, 181495, 43124, 648, 85575, 30536, 71672, 64198,
    150241, 27407, 24316, 242717, 203804, 76215, 151693, 194829, 169201, 176295, 79072, 121549,
    85836, 92467, 53978, 851, 94848, 100703, 131805, 71545, 100724, 8424, 44110, 947, 139825,
    8624, 209812, 180352, 31625, 1966, 24541, 27707, 69646, 28057, 168488, 33658, 100832, 24471,
    85852, 55233, 175864, 71135, 47078, 215469, 88572, 181065, 107710, 180449, 36479, 135301,
    43993, 48304, 71554, 92533, 131831, 19790, 9339, 1673, 134376, 109595, 211237, 2264, 231228,
    120579, 106725, 183346, 94825, 87676, 129369, 28885, 150513, 223567, 177369, 45811, 142129,
    77434, 192633, 109872, 100794, 127184, 132805, 100996, 65058, 55831, 140117, 132621, 41464,
    113901, 171958, 128113, 255752, 135427, 55419, 56534, 199398, 211954, 199035, 190709, 55226,
    172542, 205248, 119831, 47091, 79468, 165384, 169561, 76340, 107749, 140229, 246542, 274632,
    96251, 194901, 86195, 50094, 94357, 77375, 192718, 96313, 102229, 89418, 212642, 3466, 161688,
    58691, 80151, 212686, 89550, 177164, 2728, 212465, 66815, 108347, 90112, 72663, 218341, 96900,
    161870, 12484, 77679, 127270, 67083, 44785, 58768, 184469, 155576, 122571, 86143, 154857,
    140898, 145234, 240939, 204737, 170180, 75430, 276583, 257473, 137149, 157503, 166889, 155733,
    173311, 178134, 45087, 269628, 14434, 276558, 81371, 103067, 88416, 60328, 146697, 272145,
    108719, 121107, 14734, 236102, 51590, 178533, 277987, 215869, 116480, 147218, 87265, 197021,
    256882, 260573, 176006, 125192, 273089, 192241, 93530, 159216, 265646, 258019, 63024, 148658,
    279280, 278913, 277655]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [188526, 74666, 18344, 214246, 120565, 111896, 53959, 176229, 142105, 85529, 85633, 210834,
    171442, 246000, 64190, 19666, 29724, 45683, 188695, 42372, 69587, 69292, 27467, 64526, 132600,
    175375, 351, 24115, 54394, 92564, 25062, 192649, 54206, 182505, 181265, 161246, 145021,
    144946, 189383, 206851, 145047, 49162, 164245, 79978, 160065, 44588, 176930, 151157, 228685,
    271955, 45050, 102983, 185305, 283525, 180141]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [18344, 214246, 7599, 183779, 111896, 88050, 120565, 100514, 85633, 85529, 74673, 206416, 19666,
    29725, 27467, 18978, 36281, 10625, 42372, 53940, 64190, 19338, 64526, 45544, 155675, 351,
    24003, 24114, 25062, 192649, 19080, 54206, 128703, 145021, 114161, 144946, 57687, 94890,
    72169, 19914, 189383, 206851, 145047, 113819, 1771, 55604, 122236, 89170, 11951, 87663, 79978,
    129025, 176930, 44635, 238589, 12511, 83933, 180141]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [188526, 74666, 63892, 88714, 214246, 53959, 183779, 47294, 204510, 210834, 176310, 142105,
    47449, 7752, 246000, 47895, 120565, 74673, 19666, 171442, 27467, 69587, 70917, 230975, 100663,
    36860, 150911, 215128, 47459, 183678, 981, 92564, 69292, 192649, 54206, 182505, 89195, 166356,
    144946, 72169, 36530, 242083, 160065, 50814, 176930, 136682, 184584, 204442, 228685, 271955,
    102983, 185305, 283525, 46376, 180141]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [53775, 188526, 88714, 7599, 183779, 111896, 176310, 100514, 85633, 88050, 142105, 210834,
    74673, 230975, 246000, 47449, 29725, 53940, 24114, 70917, 36860, 45544, 150911, 42372, 183678,
    981, 192649, 221985, 89195, 114161, 144946, 135448, 145047, 113819, 12096, 101732, 176930,
    136682, 184584, 99424, 185305, 39570, 163665]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 18395, 27153, 203621, 26158, 23949, 18344, 47251, 204271, 70638, 139872, 83672, 85529,
    107636, 18667, 74023, 64032, 180240, 45676, 43586, 71523, 29707, 192590, 100514, 180277,
    85633, 92413, 139732, 42372, 74673, 30345, 43124, 27459, 53940, 64198, 149155, 203804, 7599,
    111896, 100572, 71672, 183779, 151638, 88050, 24003, 242717, 47823, 31625, 64864, 188541,
    53970, 24114, 25062, 72093, 121549, 8279, 44110, 78983, 36225, 180352, 79176, 273420, 166314,
    150241, 851, 151733, 168488, 128703, 65028, 151050, 161330, 92533, 155388, 351, 8597, 24541,
    181065, 180449, 135301, 144384, 33581, 19080, 36240, 55084, 85852, 19914, 28364, 55233, 55339,
    12096, 77434, 71796, 215469, 8424, 27707, 54800, 74884, 48083, 192633, 109872, 131804, 132801,
    181273, 131831, 79355, 45544, 220266, 118501, 206851, 2264, 172542, 145047, 113819, 55604,
    79468, 216189, 183346, 94825, 37092, 87676, 127108, 173162, 2472, 75200, 83933, 223567, 86143,
    164647, 49774, 142129, 1000, 134237, 69646, 30536, 100832, 26395, 89195, 26605, 145021,
    176612, 211022, 114161, 9882, 46869, 254210, 255752, 55419, 131860, 56534, 211954, 200502,
    210582, 47091, 56624, 156942, 89170, 65685, 49240, 171982, 140229, 87663, 96251, 12024, 89866,
    219276, 79978, 129025, 3286, 145670, 50726, 2574, 127776, 95149, 89968, 3466, 44589, 28720,
    197673, 177166, 3556, 2730, 4171, 90112, 72661, 238589, 161870, 12511, 67083, 28885, 155576,
    120120, 122571, 145551, 155675, 78553, 11837, 170180, 268209, 276583, 170205, 99424, 157503,
    238815, 137260, 201788, 45087, 269628, 276558, 130094, 280251, 73091, 115711, 205718, 103171,
    277727, 121107, 112431, 152955, 265397, 173844, 225856, 127374, 5831, 171779, 271659, 267639,
    82080, 39570, 87265, 256882, 93530, 125214, 179397, 29455, 159291, 255363, 279284, 63184]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [42409, 189637, 119877, 74412, 176207, 18978, 100602, 206416, 205217, 7617, 648, 194829, 92467,
    36281, 33658, 47850, 10625, 119831, 87345, 182505, 19790, 134376, 205248, 106725, 96456,
    45811, 1966, 181282, 107710, 947, 100795, 192649, 46846, 221985, 54613, 259667, 135757,
    119357, 190709, 120579, 122236, 9316, 76340, 107749, 219482, 194901, 50094, 274518, 65852,
    65865, 212642, 161688, 20851, 212465, 66815, 108347, 218341, 58768, 150513, 140898, 240939,
    75430, 272673, 272690, 14289, 103061, 249195, 146697, 22825, 192241, 258019, 167673, 63061,
    91765, 17476, 236672, 180141]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18330, 53775, 42409, 189637, 119877, 26161, 64303, 83727, 18978, 7891, 176207, 113467, 64214,
    74395, 206416, 92467, 108076, 36281, 43059, 33658, 10627, 183678, 87345, 88090, 161264,
    106042, 119831, 106725, 206759, 108600, 162088, 106, 181282, 107710, 100795, 32853, 46846,
    54613, 206413, 222018, 94760, 135757, 119357, 48476, 122236, 107749, 219482, 50094, 161688,
    44634, 20851, 212465, 46642, 57555, 94979, 75430, 272673, 272690, 235917, 91024, 269592,
    14289, 51034, 249195, 220904, 5985, 76028, 192241, 268549]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [18330, 53775, 35909, 188526, 42409, 189637, 119877, 24037, 64214, 113560, 27407, 648, 92467,
    205217, 194829, 8624, 183678, 7617, 87345, 74395, 70917, 33658, 79072, 100724, 19790, 205248,
    119831, 106725, 1966, 107710, 48304, 221985, 24471, 65058, 190709, 48476, 120579, 76340,
    107749, 194901, 94357, 150911, 96313, 212642, 161688, 212465, 66815, 108347, 58768, 140898,
    240939, 75430, 155733, 14303, 88416, 60328, 146697, 178533, 5985, 277987, 215869, 192241,
    258019, 63061, 278913]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [18330, 53775, 35909, 150231, 83727, 64214, 113560, 7891, 92467, 194829, 18791, 7617, 161264,
    43059, 79080, 183678, 27303, 74395, 88090, 70917, 54613, 100724, 106042, 77335, 205248,
    206759, 94979, 181282, 107710, 54298, 32853, 46846, 221985, 206413, 46852, 19790, 66236,
    65498, 135757, 48476, 120579, 204661, 122236, 76340, 92849, 108600, 150911, 161688, 44634,
    20851, 212465, 162088, 57133, 46642, 122375, 240939, 272673, 14289, 60328, 220904, 5985,
    91481, 258019, 63061, 245505, 268549, 278913]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 18330, 27153, 47251, 74666, 188526, 23918, 134932, 35909, 134342, 78780, 88714, 205217,
    119877, 78720, 85776, 63892, 181414, 180277, 42409, 53821, 7617, 210834, 24037, 74673, 150241,
    204510, 53978, 47449, 142105, 83672, 315, 181495, 113560, 105925, 203804, 29771, 648, 71545,
    246000, 34402, 176310, 183779, 33928, 176205, 8038, 230975, 183703, 71672, 169501, 26395,
    139872, 108076, 24541, 30536, 27407, 7863, 194829, 65028, 71734, 33658, 79072, 180352, 27862,
    31625, 183678, 1121, 77434, 1966, 215469, 27303, 181065, 48350, 192633, 76773, 43993, 100724,
    85836, 47895, 64701, 85986, 199035, 94848, 48081, 36479, 70800, 109872, 36359, 70917, 139825,
    85852, 161406, 34202, 183997, 86195, 242083, 69587, 127184, 131805, 89195, 19790, 132578,
    1545, 255752, 161505, 78412, 2167, 109595, 190709, 55233, 205248, 47091, 151807, 169565,
    76340, 140229, 50020, 21560, 194901, 87476, 96313, 77568, 220418, 212642, 107908, 37827, 2728,
    212465, 102359, 58149, 114457, 136682, 83932, 58768, 28887, 150513, 155576, 184584, 11755,
    181331, 981, 27353, 106207, 54356, 28057, 77111, 8735, 24393, 100703, 48304, 92533, 142462,
    41464, 128900, 46590, 10678, 140138, 145028, 1673, 9457, 200502, 149376, 34221, 190742, 48736,
    65664, 65685, 274632, 87676, 199947, 237249, 188779, 89834, 126887, 94357, 150911, 102229,
    188366, 101732, 21777, 58648, 50814, 80151, 28720, 108347, 4195, 238602, 96900, 12484, 77679,
    200866, 134257, 96937, 127270, 37938, 44785, 78518, 154857, 72805, 204442, 237271, 122744,
    251136, 226550, 276583, 145979, 72854, 42974, 157352, 228685, 271955, 155733, 137595, 91256,
    178134, 205853, 276558, 218591, 243436, 255012, 103067, 185305, 108719, 196374, 204934,
    237420, 242897, 51439, 189573, 22776, 39133, 60805, 127359, 5985, 277987, 215869, 169316,
    39570, 124295, 241851, 197021, 176006, 125192, 287249, 258019, 174584, 46376, 40527, 203370,
    203386, 165205, 278913, 163665, 277655]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26158, 70609, 7322, 23935, 43586, 46501, 204271, 47294, 71523, 180240, 188218, 107636, 189637,
    19499, 63910, 70638, 131783, 79139, 100663, 47459, 43124, 47947, 54206, 35551, 92467, 65560,
    53800, 45811, 851, 92564, 44110, 244709, 209812, 169201, 106725, 118550, 160065, 30345, 8597,
    47078, 1161, 27707, 69646, 69292, 180449, 947, 176295, 463, 71554, 140117, 96165, 94144,
    211237, 55226, 165384, 9231, 176887, 20586, 84778, 109208, 161688, 233345, 212686, 90112,
    218341, 67083, 102565, 165575, 177369, 99401, 269628, 154998, 102983, 73140, 226893, 87267,
    225077, 182241]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [18395, 26158, 32770, 23935, 43586, 189637, 92413, 107636, 204271, 88050, 192590, 71523, 63918,
    70638, 32952, 113, 43124, 242717, 44110, 194783, 209812, 92467, 118550, 145234, 30345, 35475,
    851, 1161, 27707, 69646, 221985, 71554, 76215, 55226, 165384, 176887, 84778, 96251, 11126,
    161688, 58691, 212686, 218341, 67083, 86143, 177369, 170180, 99424, 137149, 269628, 102983,
    115711, 121107, 87265, 256882, 182241]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [32770, 70609, 7322, 23935, 188218, 47294, 92413, 71523, 95982, 107636, 46799, 189637, 35475,
    19499, 63910, 79139, 100663, 70638, 100473, 131783, 119926, 47947, 35551, 100829, 54264,
    93791, 244709, 53800, 45811, 851, 106513, 176295, 449, 209812, 71700, 169201, 92467, 79654,
    55226, 65560, 118550, 160065, 21796, 30345, 1161, 19509, 27707, 69646, 107710, 69292, 221985,
    200446, 140117, 218298, 268088, 211237, 233775, 165386, 9231, 182478, 140064, 84778, 240095,
    110012, 79969, 161688, 233345, 212686, 102565, 77747, 165575, 99401, 256996, 150806, 218512,
    230042, 247424, 121107, 187795, 162977, 225077, 246274, 117783, 230776, 274152, 125603,
    261934]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [32770, 70609, 7322, 92413, 113, 111253, 35475, 88060, 46799, 139740, 64214, 44110, 19499,
    100473, 992, 54436, 169201, 100663, 109120, 119926, 32952, 242717, 93791, 92467, 63918, 53800,
    106513, 47947, 54264, 237243, 30345, 131783, 851, 65397, 71142, 88926, 221985, 449, 194783,
    96185, 268088, 28364, 55210, 48490, 9231, 176887, 188986, 182478, 96251, 240095, 233345,
    26823, 67083, 77747, 165575, 177369, 256996, 150806, 99532, 60013, 269628, 166956, 115711,
    121107, 187795, 249388, 147251, 162977, 245922, 182241, 230776, 125603, 174781, 261934]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [18330, 53775, 18395, 47251, 32770, 188526, 35909, 107636, 63918, 63892, 113, 24507, 83672,
    150231, 139740, 176268, 181415, 7617, 64214, 43083, 92413, 85776, 88714, 74673, 64198, 176205,
    30357, 53978, 111253, 30345, 53940, 71629, 105921, 96000, 203804, 113560, 93791, 44110, 71672,
    183779, 7599, 85567, 24541, 109485, 88050, 109120, 70917, 176310, 242717, 29771, 33585, 33658,
    215469, 8160, 25006, 32952, 135130, 76217, 79072, 194783, 194829, 26395, 182986, 27862,
    109872, 144392, 221985, 228591, 183678, 992, 27303, 36359, 31625, 199035, 2249, 160670, 27329,
    65397, 29725, 200303, 220009, 36860, 96185, 165235, 176702, 76340, 183997, 48837, 114457,
    200963, 8727, 176612, 45544, 72359, 135448, 131860, 189518, 200502, 55210, 205248, 210582,
    19939, 47091, 79468, 243212, 34202, 214448, 89170, 65685, 87676, 12024, 108600, 94357, 150911,
    89291, 80151, 4195, 2760, 109561, 42902, 102909, 121575, 86127, 77410, 102586, 131753, 93869,
    140898, 142129, 106512, 54356, 54800, 180350, 94656, 145595, 79355, 132578, 142462, 211022,
    220266, 65498, 140138, 34221, 26777, 55752, 87663, 96251, 219276, 200744, 96313, 102229,
    77569, 93977, 142659, 3522, 28720, 94927, 4171, 102359, 90112, 45894, 134257, 212355, 10451,
    12511, 173449, 66896, 90293, 30059, 184574, 67083, 37938, 87755, 177369, 201019, 154857,
    288857, 195900, 268209, 276583, 145979, 257473, 262830, 285579, 270239, 173732, 288871,
    269422, 99515, 279573, 60013, 288887, 269628, 73072, 115711, 225883, 121107, 176079, 237420,
    242897, 227432, 276666, 187795, 224333, 111785, 39275, 267000, 158463, 137908, 288911, 226704,
    230226, 208348, 5985, 153397, 39580, 263806, 249024, 117484, 239995, 256882, 287249, 62694,
    179397, 63061, 245505, 182241, 197178, 117909, 280193, 148828, 125603, 141600, 83460, 280703,
    187389, 287143, 288920, 278913]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 26158, 27153, 204271, 119877, 64032, 78720, 139872, 42409, 180277, 105900, 24037, 70638,
    100514, 43124, 43586, 192590, 71523, 230975, 27407, 246000, 92467, 74023, 204510, 85633,
    150241, 24114, 142105, 65028, 166314, 155675, 981, 27707, 107710, 48350, 36479, 100724,
    180352, 161247, 131831, 169561, 10936, 188779, 242083, 58691, 83932, 35475, 1966, 69646,
    181065, 48083, 30536, 43993, 131804, 139825, 218913, 92533, 65058, 140117, 211830, 96165,
    113878, 180435, 113903, 190709, 55233, 190742, 48736, 49240, 183346, 55339, 140229, 50020,
    89834, 21560, 86195, 12096, 101732, 2730, 212465, 108347, 58768, 28885, 93224, 240939, 170180,
    155733, 108719, 213133, 87265, 281857, 46376, 139094, 63184, 277655]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 26158, 63854, 35368, 204271, 27153, 47326, 139872, 105900, 64032, 83727, 35462, 18791,
    118309, 43124, 74023, 111896, 85633, 150241, 71143, 107710, 181109, 100724, 192590, 24114,
    19080, 180352, 166314, 981, 48083, 88090, 161264, 246109, 106042, 19914, 173162, 83933,
    155673, 43586, 24003, 24610, 87345, 30536, 135301, 131804, 131831, 55084, 211830, 55233,
    49240, 183346, 94825, 140229, 12096, 77375, 129025, 58652, 28885, 93224, 240939, 253826,
    14303, 113432, 213133, 255073, 87265, 168803, 93530, 125214, 198697, 117604, 46376, 93610,
    246289, 63184, 268549]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26158, 27153, 23918, 78720, 24037, 46799, 180277, 126841, 35462, 142109, 7516, 27407, 192598,
    78780, 19499, 150241, 35475, 30536, 78947, 246000, 47895, 29688, 24114, 131783, 36479, 180352,
    27672, 24349, 204496, 851, 48083, 77111, 230975, 246109, 100724, 237243, 169201, 169565,
    180658, 47449, 108076, 106207, 181065, 24393, 48350, 43993, 1545, 113878, 267202, 180435,
    268088, 156612, 66456, 49373, 194901, 242083, 212465, 83932, 181331, 981, 1121, 1966, 88867,
    21211, 151742, 70800, 113491, 47947, 218913, 78445, 65058, 128900, 73780, 2167, 190709, 55233,
    48490, 9231, 65258, 190742, 48736, 182478, 108479, 140229, 10871, 274632, 21560, 86195, 98912,
    101732, 50814, 77679, 21947, 85264, 133720, 226048, 203881, 58768, 101879, 72778, 28885,
    67129, 253826, 217143, 155733, 91256, 205853, 166956, 108719, 204934, 86821, 196636, 182133,
    46376, 288103, 163209, 246289, 92073, 260636, 277655]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26150, 63854, 35368, 204271, 18791, 78720, 41244, 105900, 46799, 126841, 24037, 142105, 35462,
    43124, 192590, 118309, 43116, 23991, 78754, 71143, 210538, 78947, 189833, 83727, 35475, 24114,
    851, 48083, 79229, 88090, 161264, 246109, 100724, 180352, 161247, 66456, 43594, 981, 24393,
    48350, 131804, 19306, 100996, 246014, 237243, 131831, 268088, 56593, 140646, 242083, 83932,
    155673, 1121, 24610, 87345, 194390, 181273, 119917, 19216, 24349, 211830, 267202, 180435,
    218328, 175508, 156612, 206680, 65258, 94825, 108479, 194411, 240087, 98912, 122451, 110065,
    58265, 21947, 85264, 218434, 226048, 129465, 93224, 84149, 253826, 217143, 4982, 14303,
    205853, 39158, 229389, 275145, 265201, 265747, 148247, 141537, 46376, 288103, 139094, 93610,
    246289, 92073, 228973, 141695, 139651]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [18330, 35368, 53775, 26150, 107636, 87331, 47326, 83670, 45676, 83727, 53897, 69058, 64198,
    139732, 142120, 7431, 192590, 30345, 78828, 118309, 18683, 74673, 43832, 142310, 18724,
    181415, 43586, 120490, 7599, 18791, 176270, 105900, 53970, 53940, 84614, 183678, 64214,
    161264, 197451, 43682, 36066, 105921, 7891, 133214, 71796, 19530, 8160, 74395, 109872, 183703,
    33530, 242717, 183779, 109485, 19626, 31567, 128529, 210538, 100583, 203804, 26395, 200303,
    181273, 88050, 126866, 69132, 231458, 139798, 100766, 206413, 19838, 54800, 70975, 44110,
    211513, 214278, 992, 77445, 144384, 135193, 189833, 36333, 25039, 72093, 181109, 88090, 74099,
    48083, 174864, 71143, 87345, 31627, 981, 47078, 25006, 180350, 24610, 33581, 24402, 96151,
    131804, 132801, 74884, 106512, 194390, 26605, 9869, 55439, 135452, 19903, 86020, 189504,
    140498, 77335, 65204, 1748, 140591, 163783, 106667, 21381, 161379, 9030, 55084, 156662,
    131845, 41649, 175510, 2066, 65099, 131605, 9364, 55890, 76234, 176702, 9995, 189396, 169596,
    2264, 48476, 25140, 238628, 113817, 171457, 135497, 118434, 133971, 3174, 3245, 128139, 69751,
    2436, 260704, 27976, 36989, 128755, 65662, 227128, 243212, 49180, 168963, 101558, 200425,
    199568, 206759, 154750, 56777, 56812, 28199, 205796, 112970, 113392, 120009, 96711, 93977,
    44685, 42902, 56440, 159872, 200963, 85264, 197694, 169935, 109839, 2937, 135591, 108382,
    110221, 93224, 131831, 176612, 255752, 131860, 113905, 3010, 260810, 240213, 37630, 94760,
    128787, 69715, 19939, 83969, 214331, 135780, 211593, 48612, 120505, 79440, 45982, 206637,
    169979, 10938, 65729, 92902, 108600, 125933, 122451, 149284, 102122, 155635, 172883, 73814,
    204634, 4063, 4082, 95211, 37820, 99095, 21842, 44634, 177166, 90084, 173436, 129424, 212201,
    46153, 260961, 57183, 109777, 120663, 44689, 66896, 76894, 122422, 97007, 44282, 70096, 26685,
    37907, 155555, 84108, 10531, 66102, 215682, 41449, 87755, 187676, 155673, 140898, 107085,
    94979, 49774, 107119, 65043, 142454, 211830, 242308, 222878, 34447, 2219, 57710, 246118,
    96200, 89170, 65685, 94825, 50628, 98931, 89283, 33063, 205245, 89968, 4068, 110983, 58652,
    49656, 94416, 164211, 136029, 127795, 77659, 42604, 218394, 111425, 160696, 4171, 93055,
    57133, 169866, 34344, 89607, 10451, 183408, 12511, 28796, 89653, 172175, 226048, 166422,
    142234, 238012, 102594, 129325, 133862, 78553, 203895, 66170, 11845, 79355, 28473, 79855,
    77569, 233344, 281669, 41725, 112367, 145457, 218936, 238707, 233827, 197730, 250221, 268209,
    76429, 272653, 201197, 277186, 97133, 277207, 157178, 272567, 13209, 41897, 42974, 254874,
    254258, 212879, 59384, 288355, 44966, 99418, 140967, 146245, 253841, 216219, 266777, 177864,
    143070, 262342, 260992, 288933, 170579, 157692, 38561, 270239, 222244, 206104, 173732, 166229,
    180748, 97734, 38628, 97756, 14159, 288744, 94533, 180758, 97788, 99515, 42033, 132191,
    205816, 95574, 155752, 14303, 38782, 60013, 168680, 137692, 277399, 137744, 243417, 81402,
    256552, 14506, 155883, 254395, 243459, 254124, 194811, 207835, 191502, 185333, 285234, 244410,
    88248, 220904, 205718, 103171, 194121, 130176, 103319, 210217, 213099, 219387, 81714, 253070,
    236112, 204975, 189747, 283618, 233069, 39158, 116003, 51590, 278873, 187795, 15102, 15119,
    130486, 236254, 185714, 265243, 264615, 171080, 112508, 286580, 130602, 39320, 249417, 256207,
    247791, 156536, 288945, 156555, 217424, 199156, 202243, 81961, 249460]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [233556, 132398, 51794, 120470, 245169, 39580, 39607, 227682, 167234, 76943, 61447, 288973,
    186062, 239168, 272212, 162574, 29222, 273315, 281821, 82259, 284141, 227797, 249609, 229586,
    43331, 39831, 165814, 39865, 138255, 39883, 249637, 260910, 82578, 32391, 252683, 116944,
    138340, 257311, 258329, 257794, 134316, 275783, 112685, 6725, 244224, 288034, 250709, 124726,
    275819, 247174, 288074, 16443, 109427, 147901, 217699, 124781, 276293, 179169, 230451, 251077,
    147985, 249980, 208898, 73373, 279174, 264248, 218988, 117261, 198046, 224972, 62392, 217846,
    40295, 31308, 237914, 230606, 125022, 192089, 233455, 229311, 210465, 238051, 47195, 105092,
    138959, 42145, 259427, 40466, 117378, 202913, 138977, 73401, 62514, 62569, 52926, 280128,
    267677, 148236, 256882, 209193, 91481, 117557, 250857, 267883, 117604, 172422, 267701, 284425,
    179397, 40527, 53300, 163225, 258893, 93610, 254360, 267986, 203289, 46462, 286335, 92073,
    40781, 267103, 183541, 148863, 98465, 267113, 188148, 287521, 276816, 148898, 187275, 280703,
    63516, 218209, 118099, 228973, 187323, 274364, 141695, 40971, 187351, 180049, 155411, 149047,
    285708, 41008, 139549, 35838, 143998, 144013, 141760, 151434, 268549, 149063, 244039, 92366,
    183170, 149112]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [76154, 43513, 18393, 18344, 47251, 42347, 26161, 74023, 7356, 204271, 63936, 35909, 23963,
    24102, 70638, 180240, 92413, 23949, 85633, 35981, 30305, 18667, 43124, 105869, 105840, 64063,
    64032, 83710, 64369, 100452, 203649, 64078, 78798, 30401, 183190, 36000, 43075, 24114, 105993,
    259997, 30300, 194010, 78362, 127020, 35943, 53990, 161301, 85682, 200157, 176341, 100497,
    610, 83738, 111896, 71631, 206242, 47823, 24003, 26446, 8424, 46846, 54613, 139850, 206416,
    33603, 166314, 76835, 43975, 183758, 128703, 182505, 19357, 94742, 108170, 211022, 69572, 897,
    41388, 1087, 1295, 45496, 48368, 19080, 189157, 64945, 180352, 142330, 228589, 278196, 45544,
    73664, 145047, 37006, 183020, 112254, 66136, 73736, 142129, 65397, 180449, 176279, 88376,
    32853, 113673, 100996, 78983, 121549, 64791, 267212, 10627, 259667, 19914, 194851, 210582,
    65583, 28404, 240731, 183346, 171982, 80307, 140678, 48825, 56785, 12096, 199553, 189875,
    214479, 79978, 120027, 227034, 3395, 195645, 35680, 26538, 94487, 58571, 1060, 48059, 69646,
    54298, 198868, 19159, 76521, 31461, 145595, 254210, 176658, 56534, 204661, 122236, 151778,
    26777, 109689, 219457, 34237, 101651, 20700, 96251, 88597, 49468, 129018, 30455, 129025,
    180607, 190838, 140281, 247411, 189295, 161688, 187539, 108322, 142659, 243171, 181751, 11362,
    164402, 2762, 57097, 3784, 26919, 142939, 36813, 184574, 67067, 83933, 94185, 149740, 25625,
    106472, 34744, 57555, 211633, 210067, 271803, 22366, 272673, 270113, 175464, 285579, 273222,
    81049, 278139, 99550, 269628, 81295, 249919, 14602, 115711, 121107, 227432, 25872, 245046,
    60828, 158463, 237547, 116393, 103716, 5985, 87265, 76028, 97944, 285503, 265998, 148653,
    281270, 209749]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32757, 39, 63854, 70605, 68855, 47240, 64127, 18530, 64864, 71672, 106, 113467, 142154, 150241,
    54402, 36281, 65028, 41300, 351, 183842, 181282, 100795, 192649, 41627, 69020, 145262, 269111,
    1646, 183983, 49240, 92579, 106240, 140229, 219482, 219276, 102764, 99814, 212014, 108394,
    89761, 272690, 205310, 192241, 274415, 241937, 245550]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32757, 41, 63854, 70605, 85504, 68855, 47244, 47269, 64127, 35462, 23924, 106, 113467, 54402,
    100795, 142154, 246109, 36281, 41300, 150231, 189142, 181282, 180416, 20302, 41627, 69020,
    95997, 1646, 49240, 92579, 21505, 99822, 212014, 220432, 108394, 77805, 67262, 272690, 157815,
    205310, 17012, 62766, 241937, 193193, 159726]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32757, 41, 63854, 68855, 47244, 35462, 71672, 87312, 150241, 150231, 351, 242241, 246109,
    79080, 48837, 27153, 69192, 183842, 181282, 54402, 79229, 20302, 41627, 70917, 19790, 145262,
    269111, 49240, 140229, 46954, 219276, 94927, 3854, 77760, 108394, 205310, 62766, 241937,
    246289, 159726]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [32757, 41, 63854, 47244, 64127, 35462, 31351, 71672, 8063, 18846, 35429, 69020, 242241, 246109,
    36281, 79080, 107805, 48837, 150231, 64603, 1961, 142154, 41627, 19298, 95997, 145262, 269111,
    220266, 65498, 92579, 21505, 106240, 219276, 199596, 99822, 212014, 168391, 220434, 99237,
    77760, 226744, 67262, 155730, 17012, 274415, 62766, 141537, 241937, 95725, 246289]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [76152, 32757, 41, 18393, 63854, 43512, 47244, 70605, 53779, 85504, 7356, 42347, 92409, 24102,
    85633, 64127, 180240, 47269, 83710, 64078, 31351, 105993, 23949, 100453, 233209, 100497,
    30300, 176347, 113, 181486, 78362, 64032, 26161, 35462, 35429, 246109, 76835, 69020, 92468,
    18846, 24114, 108170, 181449, 53990, 43124, 54613, 33603, 41627, 69192, 106211, 8219, 19080,
    211022, 73664, 89082, 183020, 48837, 56785, 73713, 67071, 94185, 897, 73736, 1961, 77060,
    8126, 54298, 192649, 100800, 142154, 45496, 46846, 48305, 189157, 113673, 19306, 140429,
    267212, 45544, 216114, 95997, 145262, 254210, 65498, 65527, 87630, 122236, 112887, 194047,
    214459, 109689, 183346, 92579, 21505, 171982, 20700, 151998, 50097, 149476, 206799, 12096,
    199596, 99822, 199553, 200745, 194284, 11163, 195645, 212014, 168391, 180607, 190838, 161688,
    58678, 21830, 83933, 220432, 46160, 34744, 57555, 181330, 211633, 77805, 210067, 67262,
    261076, 75630, 81295, 204359, 282679, 148245, 17012, 277515, 62766, 221723, 205608, 141537,
    241941, 246289, 281270, 53538, 284294]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23924, 106, 64063, 30305, 150231, 18667, 113467, 8597, 106206, 54402, 180416, 100795, 49185,
    102248, 44313, 93182, 269628, 193193]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [106, 19038, 8579, 23924, 64063, 64158, 30305, 113467, 64165, 106206, 54458, 49185, 26446,
    54402, 180416, 225537, 47894, 109010, 200381, 166200, 96251, 44313, 3874, 93182, 136292]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [64063, 30305, 150231, 64158, 64165, 232906, 26446, 19038, 54458, 78983, 70768, 109010, 166314,
    96251, 219276, 28494, 149740, 129552, 269628, 248695]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [55, 19038, 8579, 23924, 64158, 68959, 106206, 54458, 64165, 74712, 54402, 200200, 77111,
    225537, 70768, 109010, 200381, 240731, 114231, 166200, 96251, 219276, 28494, 93182, 129552,
    288096]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [76152, 35384, 18395, 63854, 47244, 47251, 42347, 134925, 131344, 35909, 92413, 43124, 139874,
    68855, 78362, 113, 35462, 30401, 64013, 105840, 150231, 111253, 105869, 78754, 176341, 113560,
    127020, 43116, 31351, 71672, 47823, 242241, 32952, 29771, 139850, 203649, 46480, 98649,
    246109, 76835, 194829, 27862, 53990, 26372, 119917, 19216, 19357, 33603, 79229, 76521, 87312,
    108170, 65397, 45498, 64945, 31463, 194783, 69572, 41388, 76773, 76217, 79080, 9015, 64791,
    107805, 48059, 24279, 69257, 1295, 92496, 8219, 70917, 118516, 108287, 120579, 66456, 48837,
    49468, 12728, 94487, 183842, 64735, 911, 73736, 142129, 198868, 36359, 27851, 211022, 218328,
    72359, 216140, 199288, 142189, 1760, 204661, 49163, 144993, 240731, 112887, 48704, 26777,
    206653, 37116, 96251, 88597, 219276, 258682, 50184, 21968, 36786, 26919, 169896, 218434,
    58401, 71310, 66136, 106472, 77760, 26538, 4241, 201019, 122599, 24541, 19542, 29725, 69272,
    32853, 45544, 2021, 2041, 114161, 145262, 259667, 269111, 220266, 160024, 9420, 1663, 2197,
    2249, 55586, 122103, 145289, 214479, 106885, 89471, 96533, 2692, 11333, 41505, 190861, 42654,
    211048, 57097, 195728, 200866, 44666, 134257, 58265, 229836, 122375, 3786, 122388, 110154,
    90293, 86516, 129465, 149740, 99237, 152381, 57540, 177369, 128183, 201152, 285579, 217143,
    254616, 279573, 269628, 14602, 115711, 287545, 121107, 152917, 103476, 185669, 247380, 149978,
    208043, 245885, 5747, 141237, 158463, 67754, 264385, 185900, 218725, 15360, 217454, 130735,
    103716, 75862, 224578, 239122, 5985, 280822, 107255, 282649, 143463, 39654, 277862, 284835,
    195186, 288981, 148247, 62694, 171137, 62766, 17097, 205608, 141537, 236667, 246289, 182241,
    45359, 23506, 267896, 139385, 218234, 225310, 262010, 228548, 88276, 239703, 223315]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32770, 76, 26161, 43513, 63936, 43083, 74023, 83710, 64063, 24507, 35981, 64070, 36000, 30300,
    41244, 24114, 64032, 83738, 180352, 204271, 200157, 193398, 94742, 176205, 85633, 24003,
    64926, 166314, 100452, 27329, 183758, 194010, 228591, 24102, 30305, 64369, 193984, 1087,
    19080, 77326, 194851, 76340, 85916, 12096, 79978, 35943, 26446, 43975, 189157, 54183, 36860,
    278196, 200455, 254210, 19914, 55210, 205248, 210582, 145272, 47091, 28404, 109689, 219457,
    34237, 140678, 37092, 46954, 101651, 152229, 119294, 149573, 77536, 120027, 129025, 140281,
    189295, 161688, 108322, 94927, 228592, 69970, 120106, 121575, 74226, 94185, 34744, 57555,
    180674, 11837, 276583, 218462, 272673, 142031, 249919, 123707, 81492, 201941, 88416, 236282,
    237547, 265201, 87265, 160863, 125214, 182765, 63061, 83203, 281270]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 63936, 43513, 70638, 83710, 23949, 30300, 26161, 105993, 200085, 64063, 204271, 69044,
    180352, 24102, 74023, 232906, 64032, 100453, 85633, 24114, 200157, 69020, 92468, 7356, 46799,
    24003, 142154, 70768, 109010, 35943, 18846, 64926, 237243, 166314, 30305, 26347, 180449,
    77034, 45699, 46846, 41627, 48305, 19080, 113673, 183020, 34237, 106240, 85916, 12096, 50541,
    58571, 64603, 1961, 24969, 183758, 54298, 189157, 19306, 144111, 254210, 76246, 210582,
    171508, 49871, 199051, 122236, 28404, 109689, 101651, 20700, 56785, 99822, 77536, 120027,
    168391, 180607, 190838, 140281, 161688, 94185, 220434, 90353, 257199, 57555, 90385, 89803,
    67262, 129552, 272673, 155730, 201941, 196364, 149956, 87265, 17012, 125214, 174466, 95725,
    281270]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [214873, 32770, 76, 105884, 43513, 23914, 63892, 64063, 63936, 24507, 142105, 78720, 41244,
    176205, 188526, 64032, 83738, 31154, 113312, 200157, 113630, 92468, 228591, 46799, 74712,
    27329, 94656, 135130, 100452, 64926, 7842, 237243, 109010, 30305, 1961, 193984, 26347, 69076,
    56593, 76869, 76340, 74226, 220038, 48350, 45699, 54183, 24351, 212518, 135400, 133220,
    206033, 140138, 55210, 205248, 210582, 65258, 108479, 85916, 140678, 46954, 101651, 20701,
    152229, 122136, 149573, 98912, 168391, 140281, 94927, 228600, 69970, 21947, 120106, 80193,
    257199, 50531, 84149, 218462, 223008, 285350, 103077, 249919, 123707, 276666, 236259, 229389,
    211324, 265201, 63061, 83203, 288103, 95725, 281270, 167869, 83522]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [214873, 55, 105884, 63892, 26161, 23914, 23949, 126839, 78720, 41244, 105993, 100497, 134911,
    24102, 18782, 7356, 64032, 83738, 46799, 69044, 121853, 64158, 100453, 30300, 7885, 69020,
    299, 54722, 113630, 92468, 74712, 232906, 7842, 34108, 109010, 141845, 1961, 26347, 94656,
    48208, 69076, 19080, 176645, 122136, 56785, 41522, 86455, 74226, 18846, 26267, 1060, 8594,
    24969, 182997, 183758, 45699, 19293, 48305, 54183, 144111, 55831, 212518, 76246, 235162,
    55210, 145272, 194047, 114231, 219457, 76340, 108479, 85916, 219485, 48825, 160054, 194445,
    56339, 177085, 168391, 77627, 161688, 184536, 228600, 95280, 162104, 94185, 90353, 257199,
    50541, 272673, 155730, 227384, 103077, 276666, 211324, 236365, 189672, 277515, 63061, 288103]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [76152, 43512, 35384, 18393, 55, 47244, 63854, 45759, 53779, 26161, 7356, 35981, 24102, 46799,
    181486, 23949, 139874, 35462, 78362, 64032, 232906, 100497, 100453, 19038, 134911, 121853,
    76474, 64013, 176347, 69044, 100473, 18846, 30300, 105869, 18600, 35429, 64158, 18782, 18527,
    242241, 31351, 69020, 43116, 131393, 225537, 92468, 48059, 206242, 36205, 299, 119917, 19216,
    70768, 108170, 150231, 26267, 246109, 31461, 1961, 215962, 109010, 74712, 26347, 77060, 77111,
    142154, 45498, 69219, 32853, 189157, 33603, 183020, 21587, 102886, 141990, 41611, 24969,
    106317, 8126, 183758, 92496, 100800, 8219, 45699, 48305, 19080, 113673, 98778, 211022, 36892,
    235162, 70929, 171508, 242070, 204661, 87630, 49163, 144997, 28404, 35659, 109689, 114231,
    76340, 92579, 48837, 10909, 151974, 69854, 20700, 56785, 96251, 194445, 161805, 89692, 86455,
    58401, 83915, 232921, 94185, 12728, 132709, 4241, 21144, 64603, 1060, 897, 92611, 79229,
    36359, 27850, 20302, 41627, 19306, 70917, 79080, 107805, 223131, 128919, 114161, 254210,
    220266, 77202, 125841, 76246, 66304, 11880, 120843, 188811, 55586, 49871, 122236, 240731,
    88948, 194047, 20053, 44230, 21505, 152260, 87471, 219276, 56855, 50097, 194284, 57840, 56339,
    168391, 106885, 10341, 161688, 42654, 58195, 43248, 122698, 44664, 134261, 95280, 58265,
    41522, 86476, 162104, 36786, 90293, 80193, 43296, 149717, 121056, 220434, 90353, 99237, 34744,
    102584, 257199, 34775, 90385, 89803, 122599, 98872, 58571, 251166, 267817, 67262, 129552,
    173722, 224027, 155730, 137596, 195107, 238954, 227384, 22675, 259916, 152917, 149956, 171733,
    149978, 208043, 111744, 245885, 193793, 241428, 211324, 283477, 237547, 86874, 267625, 217479,
    204359, 217887, 179337, 148245, 105245, 62694, 62766, 248695, 141537, 197137, 246289, 83367,
    262304, 181022, 88276, 165202, 53538, 149129]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [32757, 41, 64127, 47251, 83710, 85633, 42347, 92413, 105993, 113, 8063, 76835, 200157, 43124,
    66136, 106211, 216114, 199051, 112887, 151998, 149476, 12096, 180607, 190838, 149740, 57540,
    211633, 262226, 285357, 282679, 205608]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [32757, 41, 64127, 70605, 85647, 47269, 83710, 7296, 92413, 105993, 42347, 76835, 23866, 82,
    43124, 68959, 219485, 73713, 64165, 106211, 80301, 199051, 166200, 149476, 206799, 80070,
    180607, 46160, 222113, 211633, 77805, 285357, 282679, 281270]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [214873, 7296, 23866, 47251, 82, 23914, 35909, 92413, 30401, 68855, 78754, 29771, 87311, 105993,
    54183, 32952, 26372, 54722, 139850, 204496, 35475, 141845, 188219, 126839, 46480, 43124,
    46913, 69257, 94656, 76773, 194783, 129270, 65397, 41388, 131577, 1316, 87199, 199288, 219485,
    176931, 102359, 190861, 195728, 235284, 44727, 96986, 41815, 66136, 57540, 223735, 279573,
    157914, 14602, 60291, 264385, 120242, 99594, 205608]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 82, 23866, 64127, 47251, 7296, 83710, 64165, 8063, 204496, 35475, 94656, 8594, 106211,
    190240, 76773, 139902, 219485, 96702, 206799, 66119, 188219, 68930, 106206, 46913, 131577,
    1316, 87199, 71947, 223401, 36496, 80301, 30885, 66355, 1735, 192825, 166200, 190290, 223735,
    262226, 285357, 282407, 282679, 93531, 266111, 41024]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [76152, 42347, 32770, 24103, 134342, 46799, 63910, 105840, 35909, 134925, 53802, 30345, 18656,
    142105, 139740, 176205, 92413, 78720, 111253, 100501, 181434, 160568, 35475, 64214, 315,
    43832, 233209, 74673, 53978, 24507, 64369, 88714, 204496, 23991, 96000, 54312, 192598, 47721,
    54183, 206243, 43738, 27374, 128018, 85657, 29771, 105965, 92453, 33990, 94339, 77111, 183703,
    32952, 76835, 93791, 203794, 54223, 536, 28066, 106207, 69219, 78947, 54436, 47028, 24684,
    31625, 19499, 106043, 27329, 24531, 182999, 27839, 54722, 131524, 36240, 180352, 54553,
    237243, 169201, 228591, 19509, 70800, 214316, 206475, 79072, 26395, 19542, 24393, 142330,
    144897, 8735, 94656, 48350, 884, 181100, 125837, 144384, 36355, 42856, 142133, 65397, 151742,
    1295, 981, 71647, 70891, 1121, 168488, 36860, 189396, 55210, 48490, 55752, 216564, 206637,
    43975, 45496, 85001, 180435, 195565, 254380, 268088, 133220, 85852, 72131, 169596, 133691,
    79370, 108287, 101461, 254443, 3166, 257105, 10253, 88960, 48736, 44091, 266372, 194411,
    33020, 31580, 142454, 195497, 195570, 19903, 36615, 49789, 36892, 177400, 216547, 175525,
    205248, 55580, 190721, 79722, 48539, 28404, 65258, 151812, 212413, 165436, 183997, 88999,
    65510, 10678, 144425, 176702, 242066, 149376, 34202, 233606, 214448, 9295, 79488, 112087,
    79969, 89939, 65894, 131623, 261064, 28212, 21643, 215152, 187540, 136061, 3504, 80151,
    184404, 94927, 102863, 2748, 228592, 4195, 110065, 99147, 106989, 114676, 57189, 72696, 96937,
    102864, 212259, 74226, 203881, 136267, 129304, 77747, 94487, 93198, 155595, 160097, 28918,
    80264, 193730, 31597, 200446, 135357, 26746, 49163, 101651, 160054, 49373, 203821, 79885,
    198330, 98912, 85263, 199562, 200744, 94376, 205245, 149607, 242083, 215120, 233637, 2476,
    2511, 79986, 12174, 154645, 161621, 12980, 96785, 152077, 98995, 269851, 4018, 89363, 2613,
    20765, 72550, 101732, 89450, 25352, 13051, 189295, 72604, 156815, 119407, 21830, 28734, 90084,
    181547, 102359, 96573, 194460, 99853, 66834, 11453, 134257, 3762, 3786, 89684, 89705, 114509,
    156858, 83887, 86484, 266410, 229258, 187741, 56468, 223539, 142234, 83932, 136252, 77414,
    102586, 142947, 67129, 41449, 244774, 187666, 26530, 77791, 93869, 122588, 56525, 122599,
    203895, 225421, 87663, 49298, 129130, 50075, 102122, 96274, 50139, 50184, 226758, 50744,
    80028, 86295, 235115, 188366, 75218, 164885, 122314, 177445, 164412, 58720, 10401, 238654,
    93100, 206898, 200866, 44664, 77695, 136637, 44735, 136859, 249898, 90249, 99237, 136766,
    67197, 13152, 129498, 238736, 13179, 197757, 204731, 226550, 212726, 261077, 151157, 134051,
    288992, 240261, 170236, 212813, 146027, 38143, 90702, 86617, 177592, 129668, 289009, 38192,
    289035, 170353, 157263, 195988, 269948, 146084, 80941, 216998, 284494, 196017, 151199, 136888,
    214943, 241146, 256996, 281029, 157360, 150806, 149799, 77920, 44966, 72925, 257232, 288712,
    99946, 250397, 261256, 269170, 137296, 271955, 223915, 277882, 146340, 115514, 172976, 143084,
    14076, 270239, 143111, 289043, 152634, 288871, 223989, 181148, 180738, 94031, 220830, 203905,
    226811, 271827, 267308, 277348, 132191, 59905, 231342, 243077, 152722, 246057, 242555, 223008,
    262242, 75625, 285350, 205853, 166956, 262370, 170721, 14352, 259209, 130043, 14434, 191432,
    107122, 259226, 110224, 130129, 207799, 25812, 115677, 232835, 225883, 178315, 22766, 196363,
    121107, 81565, 146758, 257568, 85338, 212068, 263367, 271573]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [263846, 289063, 152992, 202006, 275094, 207959, 5392, 5451, 60670, 237420, 14806, 246802,
    158211, 283618, 187795, 283110, 116192, 236259, 275145, 270356, 124131, 197860, 236365,
    264651, 261499, 81896, 279619, 230226, 178744, 61337, 130741, 263785, 5985, 289083, 265747,
    153436, 39570, 107295, 227682, 213409, 221674, 209165, 282185, 182185, 239995, 234710, 289099,
    62632, 162977, 209193, 260573, 17083, 230658, 163044, 289104, 236605, 160437, 53117, 248742,
    259472, 216318, 209252, 171246, 281464, 86947, 218812, 254490, 160449, 271744, 197097, 62987,
    182790, 154265, 165886, 46376, 17366, 199476, 87065, 209367, 108910, 246289, 279284, 167814,
    148692, 259528, 91915, 150210, 117832, 99637, 107515, 188130, 98312, 236836, 256138, 163408,
    205193, 289128, 258177, 289148, 161168, 125603, 174781, 262668, 218183, 98465, 99675, 260636,
    40898, 159655, 92137, 265493, 225282, 23730, 289155, 276048, 244673, 180051, 73493, 18139,
    142081, 23792, 267190, 164195, 163690, 95914, 98598, 93768, 226943]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [18330, 47244, 188526, 76, 23918, 74666, 7322, 134932, 30305, 63892, 87331, 7444, 150243, 47294,
    126841, 181449, 18683, 43083, 210834, 100473, 119877, 100452, 64078, 106063, 366, 83736,
    181414, 24037, 95982, 8038, 108076, 220030, 100829, 242241, 229655, 64279, 78458, 33926,
    203648, 7516, 48282, 43725, 181495, 36094, 176341, 54264, 113491, 8071, 27407, 76787, 107805,
    106513, 193998, 19684, 230961, 71629, 109492, 180405, 194010, 127494, 87312, 33658, 19418,
    263762, 100663, 35584, 54487, 118422, 109484, 449, 163721, 54335, 190430, 230979, 75097,
    19838, 71142, 43993, 64354, 88102, 132601, 47449, 131783, 34410, 64926, 47959, 70917, 72102,
    194829, 47895, 163748, 109595, 189143, 73736, 66204, 8405, 21211, 77161, 119926, 198868,
    43945, 1416, 169501, 27717, 194373, 1583, 161505, 2128, 142189, 169947, 65560, 76558, 44230,
    65664, 76340, 110012, 87476, 133720, 183842, 133214, 215469, 135234, 180350, 100703, 88926,
    47947, 131805, 221985, 189157, 194783, 89195, 78445, 33233, 140429, 214385, 227067, 190520,
    79654, 46590, 151884, 2167, 190709, 233775, 74417, 101165, 176865, 34221, 55769, 189210,
    144330, 92876, 169799, 86195, 197542, 92904, 150911, 212642, 136802, 121010, 233345, 190305,
    37366, 203868, 71277, 22029, 282458, 183429, 247938, 57423, 97008, 173471, 121575, 152142,
    195665, 58768, 72805, 120693, 71810, 48240, 100724, 85836, 219034, 218298, 219505, 184155,
    113943, 140138, 2197, 109899, 187681, 194880, 216628, 9231, 135884, 65685, 80308, 85916,
    26665, 140229, 74479, 145600, 190203, 21560, 220394, 240095, 214479, 96313, 74135, 21726,
    86373, 31921, 212459, 80136, 120541, 90060, 21777, 37820, 215175, 101787, 72588, 214364,
    26823, 108347, 46153, 156992, 109561, 21924, 77679, 57213, 21945, 80172, 28240, 44719, 127628,
    169896, 216662, 85193, 180658, 37934, 101879, 149740, 165575, 131753, 181331, 204442, 122744,
    251136, 274643, 266460, 289178, 72854, 182888, 227208, 191189, 90874, 234119, 162369, 59452,
    269858, 213006, 59657, 59731, 218534, 254974, 67478, 59829, 99515, 155733, 99532, 252981,
    14273, 178134, 81263, 288887, 279593, 279416, 73072, 108719, 247438, 204934, 242897, 118786,
    103448, 236222, 208098, 160485, 124077, 287231, 264385, 275172, 185877, 61327, 147251, 264558,
    39654, 153549, 99585, 155308, 244666, 257970, 176006, 225077, 125192, 287249, 93538, 222094,
    17428, 246274, 45389, 117783, 230776, 261934, 267103, 187251, 289185, 63499, 286402, 166077]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 70609, 31149, 205217, 53821, 84612, 176254, 83672, 42409, 99744, 18747, 27286, 27153,
    139872, 85776, 1161, 35551, 7995, 218278, 112903, 63936, 46480, 105925, 139825, 71700, 108170,
    29688, 7617, 79139, 71672, 7863, 71545, 64791, 19357, 65028, 1966, 164809, 69292, 94707,
    78889, 211337, 136774, 25141, 199857, 34346, 66136, 94848, 200283, 69076, 150430, 85986,
    176658, 181678, 190742, 92655, 156410, 108465, 84751, 48807, 122634, 11126, 77568, 4063,
    140281, 20837, 87235, 107908, 212686, 31735, 127270, 87736, 150521, 65351, 237271, 42033,
    143174, 137633, 282518, 255012, 39607, 105268, 139054, 274152, 287128, 183170]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [70609, 43513, 18445, 176268, 53821, 27153, 113, 84612, 53897, 7836, 63936, 78780, 161301,
    18747, 85776, 71672, 7863, 218278, 139825, 88060, 29688, 46480, 7617, 109120, 200157, 105921,
    19357, 108170, 69292, 30536, 911, 127184, 64945, 176658, 211544, 240731, 151807, 108479,
    199857, 34346, 226050, 86127, 66136, 992, 1205, 48081, 54497, 151440, 64791, 119917, 1545,
    85986, 145262, 255752, 269111, 73780, 21455, 190742, 228881, 160670, 84751, 102764, 4063,
    140281, 20837, 87235, 31735, 70066, 12684, 240771, 65351, 42974, 212879, 269422, 75615, 42033,
    230051, 143172, 178274, 86821, 191582, 244198, 236238, 285436, 217454, 39607, 139054, 197178,
    274152, 144821, 246350, 183170]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [70609, 31149, 18445, 139872, 27153, 7490, 119109, 176254, 1161, 83672, 27286, 41274, 7828,
    99744, 43625, 94626, 63936, 7598, 96075, 218278, 54207, 71700, 18950, 29688, 92805, 78889,
    106091, 139825, 135082, 7552, 8177, 48081, 164809, 69292, 54497, 94707, 211337, 19238, 43116,
    73780, 94144, 25141, 190742, 92655, 108465, 174920, 204625, 90003, 77568, 170055, 114550,
    95366, 90408, 89804, 57606, 1205, 200283, 69076, 150430, 135650, 211544, 181678, 21455,
    106428, 9232, 176887, 20586, 48807, 56319, 216587, 107908, 282260, 157063, 212686, 89589,
    106955, 2829, 141968, 11585, 240771, 150521, 118486, 204870, 42033, 287748, 201913, 130239,
    86821, 191582, 110361, 85386, 138095, 51922, 35084, 105268, 100072, 127993, 63355, 166275,
    163644, 41165]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [181194, 18445, 139872, 7490, 18648, 119109, 27153, 27286, 7542, 7836, 7598, 94626, 113, 71511,
    85776, 26261, 210858, 100715, 218278, 18950, 54207, 135082, 29688, 64945, 7552, 46480, 92805,
    109120, 164809, 27851, 211337, 43116, 92655, 218371, 106955, 170055, 69572, 1205, 69076,
    94707, 176658, 94144, 211544, 181678, 106428, 9232, 20050, 108465, 48807, 92849, 12024,
    216587, 157063, 89589, 31735, 25446, 12684, 276583, 204870, 217143, 59850, 201913, 178274,
    86821, 191582, 236254, 110361, 221657, 197178, 127993, 63355]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [18330, 47244, 188526, 76, 23918, 47251, 35368, 131344, 63892, 87331, 113, 85776, 126841,
    150231, 84612, 100452, 18683, 24037, 100473, 68855, 183678, 83738, 64078, 46480, 220030,
    108076, 64279, 41244, 19690, 176341, 108170, 109120, 113560, 199976, 231203, 100715, 163721,
    229655, 33658, 19357, 246109, 85673, 88060, 29688, 66204, 71672, 218278, 190430, 87312, 9015,
    43116, 220038, 64945, 127494, 19582, 19418, 210567, 182986, 139850, 107805, 21211, 230975,
    76787, 194783, 194829, 54800, 69076, 119917, 73736, 180350, 70917, 142189, 109595, 69572,
    71810, 221985, 169501, 27717, 78445, 96185, 269111, 66305, 169947, 56593, 250168, 76340,
    160670, 140678, 92849, 96036, 183842, 133214, 992, 54356, 47044, 219034, 218298, 267202,
    220266, 163748, 223410, 140138, 197595, 199288, 223387, 216628, 240731, 9231, 34221, 48704,
    89170, 65685, 108479, 85916, 56266, 49468, 125933, 94357, 150911, 140709, 184536, 3522, 31735,
    34346, 120106, 76894, 169896, 218434, 226048, 86127, 12684, 152142, 140898, 48240, 114161,
    98728, 89052, 65498, 2167, 2197, 187681, 142611, 135894, 145600, 190202, 122136, 240087,
    214479, 96313, 49605, 218371, 80136, 80670, 136008, 21777, 37820, 187608, 72588, 212670,
    26823, 46153, 109561, 58265, 212355, 102431, 21947, 96953, 164269, 247938, 136660, 102538,
    57483, 66102, 195665, 37934, 149740, 107016, 22230, 107042, 207056, 131753, 95366, 201019,
    72805, 84149, 166572, 253826, 261221, 250260, 182888, 201502, 201529, 72977, 289203, 14087,
    217143, 93436, 269422, 143147, 59850, 91207, 4982, 288887, 269630, 73072, 103077, 51014,
    249919, 115711, 86821, 242897, 39059, 214824, 118786, 158166, 250541, 149978, 236254, 231859,
    288776, 229389, 185815, 116289, 227569, 67754, 175258, 103651, 217454, 178760, 226275, 264558,
    182133, 198395, 244666, 16998, 288803, 287249, 62694, 76733, 63061, 288103, 110774, 197178,
    249096, 148772, 45392, 92073, 267103, 187251, 63499, 83460, 228973, 273377, 63577, 246350,
    163631, 63723, 139651]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [107636, 74666, 7322, 134932, 18950, 43513, 63936, 43083, 53990, 7617, 119877, 176268, 181415,
    242717, 200157, 203649, 215469, 109484, 30305, 53897, 131783, 242241, 161301, 71629, 33603,
    7599, 193998, 181495, 7516, 64735, 106513, 183779, 176612, 165235, 199857, 113491, 64926,
    47959, 113524, 78458, 195456, 151440, 218913, 88102, 47895, 132601, 176658, 47449, 135234,
    198868, 24402, 194010, 105921, 54264, 64354, 64791, 100724, 65048, 33241, 83969, 176865,
    84751, 197542, 102764, 212642, 57423, 97008, 66136, 181331, 911, 77161, 71142, 85836, 194851,
    190709, 228881, 83820, 135943, 96251, 87476, 11016, 140281, 20837, 87235, 214364, 133720,
    173471, 180658, 58768, 101879, 67118, 65351, 276583, 212784, 72854, 212879, 90874, 289230,
    262830, 289236, 254974, 75615, 99515, 155733, 99532, 204934, 191582, 208098, 124077, 288911,
    39607, 39654, 125192, 93538, 83203, 246274, 182241, 117783, 230776, 248848, 264896, 183170,
    274057]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [214873, 53775, 107636, 43513, 78754, 113312, 35462, 53990, 176270, 64063, 181415, 53940,
    190387, 30363, 31154, 7599, 78366, 193998, 203649, 53897, 74712, 26261, 131783, 106512,
    161264, 242241, 183779, 71629, 33603, 30305, 135130, 64735, 44110, 74864, 64354, 214278,
    195456, 151440, 189833, 176612, 165235, 79229, 109872, 24402, 43682, 113524, 171432, 76217,
    161247, 176658, 90112, 71804, 64926, 47959, 194390, 194010, 105921, 85757, 134797, 181273,
    156662, 200502, 96200, 96251, 168391, 206961, 83727, 911, 77445, 131577, 25006, 24610, 71143,
    48208, 198868, 46559, 64791, 19216, 220009, 33241, 132578, 242308, 280925, 9420, 83969,
    243212, 83820, 199857, 66456, 119985, 125917, 122451, 189253, 56981, 145703, 132871, 136493,
    93977, 71248, 66136, 222536, 50531, 93224, 268209, 41897, 42974, 212879, 175563, 262830,
    133377, 212997, 67425, 254974, 99532, 210152, 255073, 282286, 39158, 194129, 15198, 272930,
    288911, 15462, 282649, 153549, 256882, 148247, 83203, 245966, 95725, 182241, 148810, 182819,
    148828]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [181194, 7296, 134932, 74666, 18950, 7322, 43075, 43513, 113312, 78754, 119877, 7490, 18648,
    7444, 36094, 181414, 7542, 366, 203648, 210834, 7552, 26261, 161264, 7966, 78366, 242241,
    71629, 7598, 131783, 7516, 92805, 193998, 181495, 94626, 47449, 54335, 47895, 77327, 77161,
    88926, 48282, 113491, 54207, 194010, 64354, 189844, 76869, 176865, 20050, 92876, 90060,
    212642, 282260, 203868, 173471, 189143, 106513, 34410, 24610, 198868, 64926, 54264, 72102,
    85836, 190476, 176658, 194851, 136383, 144330, 48807, 74479, 69481, 74135, 216587, 168391,
    136493, 157063, 214364, 21924, 180658, 204934, 191582, 287231, 185845, 257970, 125192, 93538,
    139054, 95725, 246274, 230776, 127993, 63355]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [181194, 7296, 107636, 139874, 7542, 113312, 7490, 119877, 181415, 18648, 78366, 30363, 74712,
    53940, 7552, 26261, 161264, 7966, 7599, 78754, 92805, 47330, 242241, 92468, 65029, 64965,
    47449, 19561, 54207, 195456, 215962, 189833, 141851, 29800, 54264, 74864, 189844, 258208,
    90112, 34402, 176481, 48208, 109872, 194390, 24402, 214278, 19216, 77327, 176865, 45479,
    183347, 188779, 96251, 119985, 145301, 168391, 282260, 10433, 83727, 77445, 131577, 8160,
    1186, 24610, 79229, 64926, 92496, 64407, 100814, 45699, 134797, 190476, 280925, 113967, 9420,
    245815, 194851, 173410, 79910, 92721, 189253, 74135, 174981, 90060, 56981, 145703, 136493,
    157063, 3544, 183429, 141968, 173471, 128183, 223581, 268209, 75431, 277207, 133377, 212997,
    255073, 255912, 191582, 173080, 257970, 139054, 95725, 230776, 228352, 125525, 127993, 139465,
    240698]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [181194, 74666, 23918, 7322, 76, 27153, 45672, 63892, 18445, 119109, 18950, 23957, 7444, 70683,
    139872, 47294, 126841, 78815, 43083, 210834, 71511, 119877, 18648, 100452, 100473, 47481,
    7598, 7490, 30401, 7542, 105869, 7552, 26261, 108076, 83736, 181414, 801, 31351, 33939, 36094,
    194698, 159850, 203648, 95982, 29688, 113491, 7516, 48282, 210858, 200174, 109484, 84671,
    135082, 164352, 189182, 27286, 183762, 54130, 134981, 71755, 181495, 233585, 94626, 47895,
    8405, 88912, 135270, 176279, 54207, 220167, 19418, 98672, 21211, 200207, 220030, 220239, 8071,
    180405, 54264, 218278, 35584, 32827, 47449, 69076, 131805, 94707, 230961, 169501, 88102,
    189143, 73736, 19684, 118422, 64354, 28045, 198868, 26367, 43945, 1416, 54335, 211337, 189844,
    43116, 71651, 131783, 106513, 34410, 66204, 1205, 19838, 77161, 48081, 200283, 119926, 8967,
    70917, 72102, 19607, 209802, 194373, 78445, 184155, 190520, 200486, 109595, 55642, 106428,
    20050, 44230, 174920, 20242, 92805, 8867, 71810, 54487, 164809, 48244, 100703, 19293, 189163,
    85836, 89195, 219034, 140123, 140429, 190476, 89052, 176585, 9364, 2124, 2167, 233775, 74425,
    76869, 176865, 9231, 34221, 9232, 160670, 183347, 189210, 80327, 26665, 48807, 74479, 92876,
    69481, 150911, 92955, 12999, 193657, 193574, 3382, 204625, 90060, 136802, 121010, 233345,
    215049, 106955, 2829, 114661, 170055, 72271, 22029, 282458, 141968, 173471, 102515, 31781,
    114550, 67052, 152142, 195665, 71142, 48397, 83806, 218298, 135400, 184139, 227067, 1583,
    94144, 184022, 151884, 140138, 211544, 27901, 187681, 206262, 32999, 85885, 65685, 108465,
    144330, 205398, 79868, 21560, 57817, 220394, 169799, 102737, 145301, 89266, 177030, 192719,
    132671, 203836, 145670, 95100, 205424, 166458, 120939, 114388, 44485, 251112, 194427, 233333,
    200825, 28658, 3363, 74135, 216587, 136464, 31923, 212459, 212642, 140286, 21777, 37820,
    215175, 282260, 157063, 72588, 161826, 190305, 89589, 37366, 21924, 34344, 110993, 223475,
    28777, 120665, 21945, 154830, 25446, 71276, 169884, 183429, 96953, 11585, 169896, 218434,
    189919, 180658, 122744, 289178, 177557, 276148, 22341, 58973, 87771, 223764, 286435, 4376,
    170312, 44876, 122928, 72854, 73846, 227208, 191189, 241198, 235872, 269858, 165625, 235992,
    201561, 266546, 276605, 84235, 218534, 217143, 59829, 244185, 201913, 289257, 121121, 81606,
    170773, 130353, 86821, 14778, 242897, 121225, 118786, 191582, 250541, 126183, 229379, 185845,
    35084, 221657, 257970, 262461, 225077, 278052, 167640, 150139, 93538, 76733, 285609, 186893,
    62794, 17251, 209285, 186922, 268176, 276875, 209317, 148653, 228334, 260590, 230776, 127993,
    261934, 63355, 267103, 187251, 118037, 92250]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [18330, 70609, 188526, 150243, 134932, 31149, 30305, 181449, 83672, 78458, 176229, 41274, 29671,
    195467, 76787, 71700, 100663, 43625, 43725, 35420, 366, 193998, 106325, 69292, 259997, 107805,
    190742, 92655, 215469, 180350, 194829, 32975, 132578, 219505, 150416, 163748, 142189, 169947,
    65560, 176887, 65664, 55769, 85916, 140229, 34507, 120541, 212684, 46153, 156992, 247938,
    133720, 216662, 234119, 59657, 70208, 59731, 99515, 124077, 287217, 125192, 105268, 222094,
    166275, 289185, 63499]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [18330, 47244, 7296, 188526, 31149, 181449, 85776, 113312, 64279, 76787, 193998, 54597, 9015,
    7966, 100715, 19582, 43725, 163721, 366, 107805, 92655, 125933, 140709, 69572, 180350, 27851,
    64945, 194829, 139850, 219505, 66305, 142189, 70929, 85916, 145600, 214479, 190288, 168391,
    120541, 136493, 46153, 28240, 21071, 223618, 251136, 261221, 41907, 59731, 99515, 236254,
    231859, 124077, 287231, 99585, 288803, 125192, 166275]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [7277]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [7277]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [181194, 188524, 63821, 7296, 74666, 23914, 47251, 76, 63892, 18445, 83670, 18950, 150231,
    113312, 139874, 113, 26261, 119877, 100473, 18648, 7490, 74712, 47481, 78366, 7542, 46480,
    7552, 83736, 36094, 41244, 183762, 78754, 29688, 69623, 233585, 84671, 199546, 43212, 161264,
    210858, 7966, 54597, 64337, 100715, 9015, 141851, 8967, 8071, 43116, 7598, 135270, 27851,
    64945, 160876, 220239, 54207, 19418, 189844, 64965, 92805, 230961, 209802, 47449, 220038,
    73736, 21211, 19561, 69076, 221985, 54264, 36263, 139850, 35584, 106513, 19684, 176481, 64926,
    655, 85836, 141872, 94890, 237049, 28045, 71810, 131577, 54005, 54487, 8177, 29800, 194783,
    119917, 267202, 9231, 45479, 160670, 48807, 92849, 168391, 114661, 72271, 69572, 34402,
    135234, 1205, 26282, 48244, 189163, 79356, 184139, 165949, 190476, 66305, 77327, 194851,
    69714, 190184, 176865, 223387, 46941, 200425, 109688, 183347, 144330, 85916, 79811, 92876,
    119985, 69481, 145301, 125933, 177294, 66531, 88199, 12999, 250148, 194427, 233333, 177041,
    12243, 28658, 156380, 190288, 216587, 175541, 90060, 56981, 140709, 136493, 161735, 282260,
    96535, 127272, 102431, 166406, 169896, 218434, 173471, 24610, 119926, 64407, 100814, 140123,
    218298, 87429, 227067, 248006, 199292, 2167, 34443, 136352, 56593, 32999, 89246, 102737,
    79910, 184390, 189253, 3281, 205428, 258125, 166458, 87492, 12264, 74135, 134013, 12297,
    31679, 49647, 21777, 114798, 157063, 212670, 26823, 12438, 126046, 112367, 21945, 71276,
    141968, 96953, 102538, 155407, 57483, 195665, 180658, 243242, 75431, 282478, 58973, 281999,
    223764, 219881, 162202, 170312, 286455, 122928, 218487, 227208, 191189, 217034, 251288, 4726,
    59427, 252608, 162408, 251346, 91207, 227401, 240374, 249215, 121121, 185439, 81606, 196476,
    232548, 248351, 86821, 255912, 121225, 214824, 289269, 118786, 130442, 191582, 250541, 256627,
    60747, 264303, 236254, 229389, 185845, 227569, 232561, 15358, 286043, 198395, 257970, 288803,
    110746, 150143, 76733, 289281, 62794, 289299, 205961, 213861, 253466, 17251, 168160, 203167,
    172440, 217966, 209285, 236626, 139054, 214777, 230776, 249096, 125476, 228352, 194672,
    127993, 92073, 278626, 156330, 187251, 139465, 240698, 274366, 63577]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [18330, 47244, 7322, 35368, 27153, 181414, 63947, 100452, 43083, 203648, 210834, 181495, 220167,
    76787, 159850, 95982, 108076, 107805, 7516, 131783, 71755, 94626, 78445, 7444, 189143, 19838,
    164809, 220030, 198868, 113491, 34221, 136802, 282458, 27286, 66204, 180350, 1416, 64354,
    169501, 211337, 72102, 194829, 219034, 135400, 1583, 94144, 2124, 140138, 9443, 142189,
    200486, 76869, 74479, 212642, 136008, 37820, 72588, 46153, 154830, 22029, 114550, 152142,
    289178, 271348, 261221, 201561, 14778, 242897, 231859, 116289, 225077, 93538, 105314, 267103]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [18330, 47244, 23866, 107636, 35368, 188219, 200073, 142310, 18527, 73578, 63947, 190401,
    183678, 242241, 85673, 92468, 107805, 83727, 1961, 45699, 48075, 220030, 36371, 194829,
    132856, 78445, 10433, 77445, 26437, 26347, 54356, 180350, 92496, 24402, 85757, 169501, 134797,
    1583, 161476, 223410, 280925, 140138, 192674, 142189, 109595, 169947, 34221, 122637, 80124,
    136008, 72588, 46153, 212355, 22029, 271348, 268677, 289203, 260699, 231859, 116289, 217454,
    213984, 245476, 95725, 228464, 218218, 271251, 228973]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [7277]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [23866, 26132, 35368, 27153, 63947, 188219, 107669, 29699, 142310, 43083, 30277, 203648, 45628,
    18527, 200073, 92546, 131365, 98665, 8012, 113468, 181495, 74900, 190401, 73578, 242241,
    149155, 63877, 176279, 131412, 85673, 83727, 78815, 159850, 3010, 206567, 37741, 7444, 27286,
    189143, 26437, 48075, 84976, 128048, 54298, 225970, 132772, 36371, 135082, 92468, 220060,
    135468, 190749, 120009, 96869, 10433, 161902, 56462, 36037, 1961, 77445, 26347, 92496, 200365,
    164352, 133142, 55864, 155383, 206524, 122637, 177030, 95100, 210681, 219307, 197576, 140286,
    106897, 93027, 2673, 46153, 136133, 260831, 145950, 286023, 103146, 51253, 146857, 14778,
    285409, 260703, 116289, 156258, 186922, 193592, 91717, 213984, 228330, 228464, 271251]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [181194, 35368, 7296, 18354, 45424, 23914, 113, 87331, 46799, 139874, 63892, 105884, 134925,
    45676, 111255, 85776, 113312, 204496, 120490, 150231, 18656, 139732, 181434, 404, 92546,
    36037, 29652, 74712, 78366, 53940, 142310, 18527, 78754, 83727, 18648, 133675, 134423, 31451,
    121869, 54223, 176310, 18931, 18979, 31256, 54183, 85673, 161264, 242241, 113560, 120430,
    54005, 131365, 160876, 166303, 1961, 131577, 26347, 8207, 168492, 54722, 8279, 48240, 194783,
    127524, 92468, 71804, 94656, 79229, 92496, 19293, 19646, 128537, 227052, 65029, 215962,
    107805, 77445, 36371, 214278, 131520, 139850, 35617, 69572, 71810, 85753, 79072, 19216, 79055,
    42856, 48208, 144384, 100800, 221985, 244709, 237243, 69257, 8967, 43212, 8019, 69219, 8546,
    79198, 220038, 24402, 175508, 30595, 189504, 34443, 177400, 79689, 216547, 70929, 65258,
    258208, 85916, 79488, 45699, 200446, 135357, 156662, 218328, 2021, 44041, 31643, 195481,
    220266, 280925, 19889, 86022, 156612, 189396, 25140, 56593, 55586, 27818, 65013, 9251, 46941,
    45479, 92579, 66456, 237049, 174920, 206524, 274632, 88199, 69859, 34616, 161654, 95211,
    118594, 164412, 42654, 228592, 110065, 72630, 75361, 112367, 200866, 210884, 55831, 142462,
    267202, 114161, 190476, 164631, 98888, 165268, 3010, 76246, 192809, 111710, 214331, 108483,
    142512, 109660, 56684, 209989, 1859, 44169, 101968, 128763, 65662, 173398, 223387, 49163,
    106430, 190749, 44083, 194411, 114059, 162013, 194445, 251021, 49438, 199598, 122502, 31884,
    120009, 102103, 2476, 145776, 11205, 225403, 197657, 80049, 134578, 177085, 102259, 12297,
    182574, 10309, 218371, 140709, 25352, 77627, 10341, 136493, 184536, 80151, 21842, 102863,
    3557, 2692, 11333, 183025, 190668, 46110, 4195, 129052, 3638, 211461, 140332, 3766, 120665,
    177466, 226541, 140356, 90262, 177213, 66051, 218434, 25580, 154844, 46559, 135400, 216140,
    48566, 34264, 118434, 135786, 206058, 184268, 119733, 49069, 200939, 211969, 128998, 69751,
    206593, 243202, 140646, 106240, 190202, 145281, 75157, 152260, 119985, 122451, 127772, 87492,
    250148, 134252, 114400, 12243, 156380, 56981, 37810, 164885, 114798, 281677, 3522, 49701,
    3544, 90086, 111425, 177445, 96573, 187620, 114841, 93100, 44666, 58265, 76412, 270269, 89692,
    136637, 78499, 77278, 89740, 142226, 69352, 2316, 163816, 187570, 160054, 165506, 203811,
    11384, 180649, 26952, 218936, 223539, 75266, 22274, 90453, 84149, 223581, 267817, 114994,
    282478, 115096, 277207, 240261, 166576, 30074, 4305, 164897, 281999, 87788, 59119, 233976,
    219881, 4439, 97258, 257218, 252572, 219551, 272026, 72866, 201352, 41897, 289318, 195075,
    13582, 38351, 173221, 285311, 220701, 162318, 227256, 162358, 160957, 266756, 115391, 253841,
    181863, 244156, 210951, 250424, 149854, 235946, 32059, 269170, 260992, 289236, 212997, 144569,
    274711, 289203, 210103, 143111, 152634, 236040, 33105, 238869, 146373, 180748, 254616, 273373,
    207612, 32084, 75615, 14527, 227384, 282536, 60169, 204892, 157914, 272012, 207797, 81432,
    25812, 249195, 248288, 207835, 22745, 196348, 81565, 246662, 60381, 60396, 265354, 224190,
    108721, 238079, 283613, 167080, 111175, 196476, 112457, 232554, 81645, 238255, 81674, 265272,
    271853, 158095, 170812, 255073, 219387, 246774, 217364, 213150, 126158, 233016, 132343,
    289340, 194129, 149978, 264303, 118846, 278676, 283814, 15119, 245885, 264309, 5731, 5747,
    260749, 130569, 267010, 181993, 286588, 119547, 251443, 270379, 275157, 185815, 116303]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [283476, 15198, 236365, 265012, 110399, 199156, 121466, 261504, 39407, 208273, 231977, 234285,
    124162, 178730, 217454, 6233, 124536, 215009, 249541, 221457, 178884, 283860, 202524, 257075,
    15998, 130894, 288591, 205038, 235225, 289354, 281824, 191953, 188434, 61848, 16043, 39801,
    252813, 116884, 264692, 208675, 32319, 164083, 112665, 195299, 286063, 39829, 6525, 158749,
    228733, 16268, 253890, 108816, 133594, 219970, 205568, 240449, 143573, 61905, 124726, 288074,
    236421, 158836, 29278, 147901, 198002, 186469, 275829, 62044, 213655, 280094, 180960, 104722,
    198028, 117453, 273062, 125144, 198395, 186816, 105178, 179337, 282329, 148247, 62694, 156568,
    267881, 117604, 277515, 84459, 225096, 205875, 289104, 239540, 289299, 168168, 275941, 225191,
    53174, 234923, 268810, 150190, 83174, 188487, 213943, 62987, 148602, 222983, 139054, 288103,
    213984, 139094, 150199, 246246, 87065, 267986, 270548, 150876, 179604, 175300, 243955, 263749,
    245614, 259556, 125476, 174721, 117909, 98357, 205195, 148810, 289369, 182819, 192521, 270595,
    125661, 159615, 163481, 262304, 287521, 277618, 171328, 289385, 26100, 45418, 289392, 63577,
    139511]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [18330, 76152, 53775, 35384, 47244, 188526, 76, 32770, 47251, 107636, 131344, 41244, 92413,
    84612, 7599, 43832, 35909, 46480, 30345, 78720, 35475, 105840, 100501, 30363, 181415, 68855,
    183678, 33196, 18724, 64214, 26261, 7966, 142105, 43682, 35462, 100583, 85178, 47721, 163721,
    93791, 9015, 189833, 100473, 210629, 134797, 43116, 77149, 139902, 48350, 109872, 70917,
    128022, 33603, 141845, 180350, 69076, 76217, 194829, 65397, 1186, 25039, 1295, 24610, 64945,
    54436, 119917, 266372, 133214, 46913, 19838, 54800, 33530, 45498, 140123, 131860, 242308,
    9420, 199288, 144425, 65210, 49180, 240731, 200427, 160670, 88995, 48837, 101651, 96251,
    172130, 211046, 212201, 89607, 11484, 156862, 97007, 58401, 66102, 981, 71647, 992, 106512,
    8160, 25006, 194390, 85001, 248006, 65498, 94760, 176702, 142189, 205248, 34200, 101558,
    183997, 108479, 206637, 28475, 98912, 200744, 168391, 21643, 20755, 145703, 189295, 12390,
    212670, 28720, 250138, 24812, 4171, 102359, 46153, 34346, 3786, 206071, 66896, 114509, 136859,
    149717, 128183, 233827, 268209, 134051, 140967, 252608, 133377, 22406, 14031, 95506, 270239,
    269422, 244063, 73072, 103077, 187795, 236254, 264615, 229389, 112508, 156536, 288945, 70289,
    15360, 250857, 63061, 236667, 95725, 93610, 246289, 174675, 159443, 249096, 197303, 92073,
    267103, 225261, 267113, 99675, 228973, 40971, 228548]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [63854, 26150, 126841, 24507, 192590, 176341, 176205, 176270, 53897, 69044, 83738, 210841,
    203649, 31625, 109010, 47330, 24541, 64791, 53990, 78828, 19509, 7815, 19499, 72093, 131804,
    29771, 255752, 269111, 140138, 34221, 21947, 120106, 169896, 183842, 64735, 1166, 66204, 8735,
    181109, 169501, 176612, 180435, 211022, 176658, 66305, 187681, 69715, 200709, 112887, 20701,
    65733, 122136, 94357, 149284, 79969, 189253, 136008, 187608, 282260, 93977, 119407, 194460,
    10433, 134257, 129268, 159872, 129465, 41815, 157342, 269569, 99515, 110224, 14602, 115711,
    278873, 141237, 236259, 275145, 46376, 245966, 183541, 167869, 218209, 187323, 187351]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26161, 26150, 63854, 23949, 82, 18782, 126839, 23866, 188219, 24507, 53897, 176341, 203649,
    192590, 29771, 121853, 31627, 109010, 53990, 78828, 19561, 72093, 54298, 131804, 8853, 255752,
    269111, 77335, 87471, 41522, 86455, 96986, 169896, 140402, 41388, 106317, 183758, 181109,
    169501, 131597, 98778, 176612, 211022, 69715, 108287, 194047, 108184, 199568, 154750, 122136,
    89849, 56812, 162042, 92721, 176931, 194073, 190861, 189902, 10433, 129270, 159872, 129465,
    41815, 272653, 157342, 250341, 146397, 115711, 198535, 141237, 247791, 208293, 218725, 62766,
    253647, 183541, 218209, 240698, 187323]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63821, 63846, 26150, 82, 23866, 200073, 7490, 119877, 24507, 188219, 176205, 31625, 24531,
    73582, 106207, 121853, 228591, 19690, 190401, 83738, 92805, 34402, 33990, 48075, 134237,
    176481, 29771, 140138, 176865, 34221, 188779, 21947, 140402, 26437, 8735, 19561, 70804, 64407,
    106043, 113967, 66305, 77327, 69714, 231415, 165436, 183347, 108184, 65733, 89849, 102122,
    79969, 189253, 175541, 136008, 187608, 282260, 93977, 156815, 119407, 194460, 10433, 129270,
    83887, 102538, 75431, 157342, 77920, 199369, 46376, 230776, 139465, 240698]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [63821, 26161, 23949, 63854, 23866, 82, 7490, 18782, 188219, 200073, 181392, 190401, 100232,
    31627, 23991, 78828, 121853, 109010, 73582, 8853, 193279, 92805, 48075, 134237, 176481, 54298,
    131804, 204551, 66305, 77335, 176865, 87471, 86455, 299, 140402, 26437, 106317, 8735, 181115,
    98778, 55084, 255752, 77327, 165436, 108184, 199568, 154750, 89849, 99814, 162063, 79969,
    189253, 175541, 282260, 99095, 194073, 10433, 77695, 129270, 159872, 80178, 129465, 41815,
    102538, 4603, 157342, 149799, 250341, 198535, 199369, 208293, 192221, 125209, 240698, 187323]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [18330, 76152, 63854, 35384, 23949, 53775, 47244, 26161, 23866, 47251, 53779, 82, 126839, 83670,
    131344, 85512, 181392, 100497, 18782, 24065, 84612, 68855, 69058, 188219, 134911, 18724,
    35462, 35475, 121853, 43682, 98649, 100473, 106063, 183678, 128018, 1186, 31351, 190401,
    78828, 100583, 139902, 192590, 77149, 189833, 43116, 27352, 46913, 77060, 54298, 54436, 31627,
    109010, 204551, 141845, 73582, 299, 981, 1060, 68930, 8594, 140402, 181642, 24969, 8168,
    25039, 134237, 180350, 24610, 19561, 8219, 87199, 8853, 49180, 200427, 96986, 25006, 106317,
    19838, 74395, 76773, 131804, 45498, 20302, 31463, 119917, 55084, 181561, 255752, 240213,
    57687, 77335, 122221, 119830, 171508, 242070, 55975, 194047, 96251, 89849, 87471, 92721,
    106885, 194073, 102359, 129270, 260831, 58319, 159872, 41522, 86455, 77395, 36786, 200963,
    44735, 121739, 75261, 64603, 133214, 992, 8126, 183758, 109872, 181115, 33603, 131597, 98778,
    131845, 154712, 235162, 2264, 132654, 246118, 144997, 21465, 101558, 206637, 219485, 151974,
    162042, 99814, 200745, 162063, 25323, 206290, 168391, 145703, 99091, 44634, 10382, 41725,
    247523, 96546, 93055, 89607, 161876, 10433, 95280, 44689, 235284, 145477, 80179, 102922,
    129465, 58401, 149717, 41815, 251166, 134051, 97133, 223735, 157178, 149814, 270279, 281362,
    250341, 140967, 13757, 97638, 141038, 146397, 260343, 14209, 289409, 279610, 198535, 143197,
    171733, 111744, 199369, 141237, 268630, 156536, 211324, 130660, 118911, 153272, 208293,
    120246, 93531, 62766, 253647, 246289, 46462, 92073, 267103, 267113, 139362]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [26150, 55, 43512, 92413, 30401, 53897, 24102, 78720, 64158, 41244, 30363, 105869, 210538,
    35909, 107636, 180241, 200150, 30345, 46480, 33966, 18846, 64214, 9015, 70768, 199288, 144425,
    65204, 162104, 47078, 54800, 32853, 9030, 120843, 50097, 190290, 21643, 12349, 161688, 44685,
    66896, 42902, 11484, 13723, 270239, 187795, 231944, 241428, 236667, 183541, 99675]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [26150, 55, 180197, 43512, 53897, 7291, 43618, 24102, 210538, 18846, 64158, 53850, 107636,
    200150, 33966, 106559, 209796, 29688, 64214, 26267, 106211, 27673, 70768, 80301, 204661,
    168963, 56775, 47078, 25054, 24564, 190240, 36359, 1350, 206242, 223401, 211022, 30885,
    140483, 120843, 21505, 84020, 122637, 50097, 102122, 161688, 26882, 162104, 90305, 102538,
    4603, 152597, 270239, 194121, 187795, 130602, 241428, 217424, 226893, 183541]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [188526, 63821, 18429, 200073, 210820, 105840, 43618, 142109, 78720, 41244, 35909, 193279,
    46480, 30363, 107636, 180241, 47385, 33196, 26261, 1121, 180315, 176481, 252822, 209796,
    33966, 199045, 65995, 26437, 25054, 24564, 200150, 259815, 154578, 140123, 19870, 248006,
    2167, 122637, 190290, 21643, 175541, 189295, 156807, 77695, 11484, 94945, 233827, 4603,
    123633, 227401, 288945, 70289]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 7291, 200073, 180197, 63821, 55, 43512, 43618, 18429, 118342, 41244, 105840, 35909, 193279,
    24102, 64158, 46480, 30363, 210820, 64214, 23924, 180241, 29688, 35576, 172722, 180315, 27673,
    53850, 47385, 176481, 25054, 220009, 25093, 9900, 30885, 2167, 156807, 77695, 162104, 11484,
    90305, 4603, 152597, 103738]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [76152, 63846, 63821, 188524, 23866, 82, 47251, 32770, 76, 63947, 83670, 41244, 7490, 18639,
    105840, 107669, 24065, 188219, 181392, 119877, 63877, 142109, 193279, 100501, 43832, 78720,
    160570, 47483, 26261, 27329, 23991, 190401, 200073, 35475, 46480, 73582, 210858, 259747, 7966,
    29771, 64214, 100232, 183762, 131412, 100715, 220239, 233585, 85715, 30363, 54264, 100473,
    68855, 106207, 1186, 29759, 214316, 69076, 149155, 106043, 92805, 77149, 48075, 128018,
    252822, 74900, 43116, 140402, 34402, 19690, 125837, 199546, 54436, 135082, 79157, 192623,
    228589, 71647, 24610, 8916, 9302, 1121, 26437, 176481, 24635, 176415, 8735, 132856, 141845,
    136352, 133691, 190721, 176865, 231415, 266372, 188779, 20765, 981, 8594, 19509, 1295, 70804,
    109872, 54298, 36355, 19271, 55084, 180534, 248006, 144425, 66305, 2197, 26746, 238628, 79722,
    242066, 149376, 32999, 74751, 56216, 183347, 48807, 11954, 79885, 145297, 96785, 28212,
    190288, 216587, 168391, 21643, 31679, 80124, 10357, 282260, 102359, 58720, 231497, 77695,
    161902, 260831, 156858, 141968, 46913, 19530, 19561, 64407, 119917, 64965, 85001, 140123,
    31580, 72131, 113967, 176702, 77327, 192674, 235162, 69714, 189530, 34200, 200427, 160670,
    108184, 199862, 151974, 266494, 89849, 122637, 69481, 79910, 184390, 73680, 79969, 189253,
    3281, 92959, 111384, 12999, 100271, 56409, 152077, 28658, 219307, 134013, 188366, 175541,
    30969, 90060, 189295, 93027, 2673, 12390, 212670, 156815, 172130, 2748, 181547, 128555,
    126046, 10433, 129270, 21945, 114509, 83887, 232705, 80178, 266402, 164269, 58401, 149719,
    102538, 226550, 77858, 157342, 149799, 217034, 251346, 286023, 218591, 130143, 227401, 240374,
    112401, 85338, 185439, 146857, 86821, 255912, 118786, 5543, 236136, 191582, 187795, 199369,
    137819, 260699, 110336, 267059, 153848, 248637, 225637, 192221, 288803, 110746, 35806, 276340,
    17251, 172440, 192333, 271744, 190121, 46378, 213964, 260942, 246289, 87080, 289429, 218047,
    230776, 188130, 92073, 228464, 231393, 225282, 240698]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [47244, 203621, 35384, 35900, 42347, 107636, 131344, 84612, 92413, 24507, 134342, 47449, 183678,
    29699, 33990, 121853, 189833, 64383, 65397, 43682, 655, 84671, 93791, 9015, 31625, 176205,
    35462, 8160, 194829, 36211, 189844, 54553, 218298, 65717, 19673, 135234, 64926, 194390,
    209802, 161476, 199288, 140508, 245815, 169596, 194880, 183997, 88999, 28475, 102122, 50139,
    226758, 194427, 197576, 145703, 46153, 72271, 73072, 265368, 271573, 218812, 209270, 225261,
    218218, 228973]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [23949, 47244, 203621, 35384, 35900, 131344, 107636, 84612, 18782, 100600, 27211, 183678,
    210841, 204516, 18726, 121853, 189833, 106317, 181115, 131804, 43682, 93791, 194829, 150403,
    65717, 35462, 8160, 200150, 36211, 209802, 33603, 246118, 154750, 86455, 33196, 194390, 45498,
    76217, 8672, 28344, 140508, 77335, 176732, 199568, 9792, 88995, 28475, 96251, 2526, 12965,
    28605, 261064, 197576, 145703, 101721, 194073, 136859, 41815, 170164, 157178, 208293, 150081,
    256921, 209270, 288159, 258401, 228973]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [78339, 26132, 42347, 107636, 53870, 18509, 176205, 113468, 7444, 47449, 7552, 181100, 45628,
    36094, 64337, 8012, 30277, 64383, 182421, 100821, 172722, 189844, 159850, 204516, 200150,
    93791, 35462, 8177, 220166, 54553, 209802, 31625, 140508, 109603, 252538, 206567, 197523,
    261064, 194427, 37741, 187741, 197708, 19673, 19542, 128048, 64926, 26395, 200365, 2040,
    10678, 190184, 166332, 21455, 225364, 155383, 9792, 88999, 65717, 102122, 106869, 197576,
    49647, 140286, 101721, 89450, 96869, 11585, 57483, 157178, 59147, 227208, 271999, 14148,
    169247, 51253, 158211, 39144, 156258, 186961, 193592, 203456, 289155, 271251]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [35384, 203621, 18429, 210820, 78339, 35900, 26132, 47385, 18509, 131344, 53870, 18782, 85512,
    7444, 204516, 64383, 210841, 18726, 100821, 121853, 220166, 172722, 106313, 214292, 655,
    36211, 159850, 189833, 35462, 43635, 27688, 43682, 200150, 209802, 70768, 10678, 211551,
    252538, 220294, 69892, 28045, 19673, 8160, 8177, 128048, 100968, 64926, 194390, 149233,
    200365, 144407, 28344, 77335, 176732, 194880, 21455, 151932, 225364, 46038, 88999, 89872,
    2526, 164398, 80429, 145703, 101721, 194073, 96869, 170164, 243255, 286909, 157178, 220085,
    14148, 286505, 235190, 208293, 225261, 139362, 228973]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [76154, 23949, 63854, 180197, 63821, 35384, 188526, 23866, 23924, 82, 26161, 32770, 18429,
    85512, 131344, 27211, 63947, 53779, 41244, 35900, 83670, 105840, 210820, 204516, 35909, 24065,
    107669, 43618, 200073, 193279, 18639, 205338, 160570, 188219, 85529, 47385, 18782, 69058,
    154496, 46480, 100501, 210873, 43682, 78720, 35475, 181392, 35462, 18726, 29745, 200150,
    149233, 139902, 85715, 149155, 150403, 190401, 106063, 30363, 54298, 1121, 31179, 172722,
    8594, 140402, 106317, 26282, 128048, 214316, 199546, 252822, 8916, 189833, 43116, 26437, 1186,
    112148, 69076, 181506, 36302, 259815, 100743, 88523, 204551, 184147, 176732, 11954, 78896,
    92805, 24610, 24564, 19561, 74696, 181115, 194390, 70768, 192623, 216174, 55084, 181561,
    46877, 9350, 113967, 77335, 26746, 133691, 199045, 32999, 74751, 56216, 220294, 2526, 44413,
    169436, 145746, 65995, 161902, 206071, 260831, 162104, 11484, 121739, 29688, 133214, 77149,
    27352, 46913, 19534, 8168, 176481, 25054, 24635, 176415, 36355, 19238, 31543, 131597, 190501,
    85965, 98778, 55864, 45544, 19870, 85977, 2167, 77327, 189530, 242070, 246118, 144997, 165436,
    46038, 183347, 151974, 96251, 89849, 131947, 122637, 99814, 79957, 162063, 163853, 92959,
    149623, 111384, 96785, 164398, 131996, 161668, 89363, 197576, 183253, 2681, 156807, 2708,
    194073, 93055, 42681, 126046, 231499, 10433, 77695, 129270, 86455, 80178, 70082, 94945,
    129465, 177499, 251166, 134051, 157178, 99923, 146084, 4603, 220085, 274698, 286172, 286023,
    218591, 123633, 279610, 22683, 235190, 227401, 274107, 121126, 155975, 199369, 137819, 235355,
    208293, 61224, 120246, 265998, 209270, 95769, 92075, 159628, 17961, 139362, 267128]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [47244, 203621, 76, 47251, 142109, 29771, 26261, 100600, 100473, 128018, 189845, 33196, 8735,
    252538, 200427, 63877, 68855, 68930, 125837, 109872, 100968, 54436, 140123, 248006, 149376,
    92679, 106737, 66604, 159872, 75261, 58401, 198535, 130660, 116331, 263527]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 47244, 203621, 55, 7291, 18806, 100600, 100473, 388, 25093, 68930, 48230, 134237, 54436,
    27673, 200427, 92679, 106737, 66604, 96765, 26874, 159872, 235496, 102922, 58401, 90305,
    152597, 152645, 130660, 99634, 260778, 198207]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [203621, 26132, 76, 142109, 30277, 18806, 26261, 27329, 100600, 233585, 53870, 128018, 262512,
    54264, 220166, 181448, 54379, 31510, 63877, 388, 19673, 54553, 88353, 10678, 252538, 200427,
    28212, 47483, 71647, 71651, 36134, 54807, 125837, 100968, 1382, 54432, 200365, 140123, 180534,
    211551, 144425, 149376, 231415, 89886, 96490, 219864, 211945, 243255, 14148, 267059]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 26132, 7291, 131412, 142109, 18806, 27329, 100600, 26261, 139950, 63877, 18736, 181448,
    18972, 176557, 53870, 388, 19673, 54807, 54553, 10678, 252538, 68930, 71651, 48230, 134237,
    1382, 140123, 25093, 149376, 92679, 96765, 44478, 96490, 26874, 159872, 200894, 111443, 75261,
    219864, 211945, 97288, 229345, 152597, 152645, 130660, 267059, 99634]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo5.R04.PosZ
