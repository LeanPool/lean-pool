/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.NegZ
/-- Packed bitset 0 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask0 : Nat := sunMask% [
  "g12/6c444f444f4f446cffcccccf4f4f4fcf444ffffddfffffff44667fffffffddffffffcccf4e446f4f5f",
  "4f44c4cf445fffffffff5f5fffcfcedccccccfececcfcfccdeceecfecdccfddddfdfcfccccdffddffccccc",
  "ccecfcffffffdddfddefccdcdfddffefffeefcecccdddffdffffffdddffd4f4c54cffc4f6c4c4f4f4d4456",
  "7cf6cccdccf66f666f6e66dffdfd74fc44g12/dddfdfefcccc464c64455f54ffffff445ff4ffffffdd5ff5",
  "cff4f4d444ff7e66ff4c6ff4446cf6ccecfc445ff4ff4fffdffffdfccffcecedfcffffffdddffdefccfc77",
  "77f7f55ff44444ff445ff4ffffff5f5ff5cfecdefcccfefddddfccdcfeccecffdddddfdccfcecfccceffff",
  "fffcccfeeeeefeffffffdddfdfefdccecedceeg12/ccdffeffffffdfdfffff4554f44444fffffffc4464f4",
  "6cfffcccfcf45f44ffccccg13/56474fffffffddfddffecccf6cc64f55f44fffffff45ff4fffffffd5f754",
  "fc4f4e7c444ffc54f47c4fc47ecffcfcccc77ff774fd44fdffdddffffff57e47fffffffdfdfdfeffccc47e",
  "46447df446fc444g12/5fdf7d4f547fc4444fffffff44444f447dffccccff4f5f5f4f544g13/45647fffff",
  "ffffdfdfefddcf4e446fc55f4f4c444f445g15/efecdde4544f6c544fffffff646ef7ffcccd64ff456f444",
  "5ffffddfccccd646477g12/efcccdg12/744c65eeg10/7d5f756fe676e6e6e76ee66f76f666e6eef6eefef",
  "e66ef666fe666fffffff6e66666e676g12/effeee6ee66667ff66eeeeee77fff7ffffff7fff776f6e76f64",
  "cec6e4c6f46fce6466cf6cecdec464f6cff4c6ffffdfd76fef6f66d74ffffffdfdffdefccecf74f64475fe",
  "44ffc64d75ff5ffffff5f7f75cfccfcfcccfceccfffccccfcceeefeccfdfcdddfffcfccfcfffffffeeefee",
  "eeefeffffffdddffdefcffccefcfecddffcdccdfcccdffcffffffdddffd5f44d4f4f4c46c44cf4444fcfff",
  "fffcccdcd555fd5cf44f4dfffddfcfcccf564f4ffffffdddffdefdccc4644ec4d5fcf4444c46f5ff4fffff",
  "f5dfffffff4f4f444f4fff5fff666f6f46ffefcccfcfc4ffcffc4fffffdfdf4f4fcf464f4g15/cfef744f4",
  "f55ffff4f4fff45ff4fffffffd5ff54f6454c444446f444fccefcc446ff6ffffff4c4fc44f4f44dffdddff",
  "ffff6464f4ffffffdddfdfefccccc74f64475f44456445445ff4ffffff5d5f75cfecdcfcccdfeccccfffff",
  "ffecedfecccdceffffffcffccffffffffcccccdffdfdffffffdfdfddefccfececcfccddfccccccccccdffc",
  "ffffffdddffdcfccdcddcccceffeefcfcccccdfcfecdccdcddcfcccffccedffdddfdcccfddecfcffffffdd",
  "dfddefcccccfdcecefffeeddcecfcfdffeg12/6f6676eeeeeeeeeeef6666ff666ef6eeeeef666f66g13/6e",
  "666766776g12/efeeee7ff77767ff66efeeeef6fff6ffffff7ffff7ffecfccf64647e646f466ff6466cf6d",
  "ffdfd4e6f664f64f4dffdfd777575cefcfcg14/ecec4e64e4cffffc466464g12/dffffdcfccdcffffff6c4",
  "44f44444c446ffecccccc444f4dffffffdffddd74444c5dfffdffffffdddffdefccccc7446c4fffcd44c44",
  "c445ffcffffff5dff7def6676ee7666ef66ffee6666e76ef7efeeeee76f76ef67f6fffffff6f667e666f7g",
  "14/eefef77f7fe77ff6e66666ef7ff6g12/4f44d5cc44c4ffffff4444c4446cf7ffffff545fc46f6fe6dff",
  "dddffffff4f64ffffffffdddfddefecccd755f5ffffff6444c46f5ff4g14/c67fcccceeec446fd646e4f46",
  "ff6ffdffdc44f64df7575fffffff444f6c46474ffffffdfdffdefccfcc65466f5df64e44fe4c4fff4fffff",
  "fdd5f7deff6f6c4f4f4ecf4ffc4f4f4c4ffffccfcfec4fff4cff4f4fffffffcfcfcc4f4f4ffffffddfffdf",
  "ffcfccefcfffffffff4f4fcc4fffcffffffdffff5cfccfcc44c646e4d4fffffff446cffcccefc444f644f4",
  "cf4dfffdd7f4c4445fc74g12/efccfc464c644d5f544c4f44cfdffcffffff5d5ff5ffcfdcdcccccfdddfff",
  "dccccdcfcfeffdfdffeeffeffccccdffdddfdddddfceffcffffffdddfddffcffcdeececdddfccdcccccdcf",
  "ffeg12/6f4cf6e5c4f66d444f6544c6656ff6effcce6f4f466fff46fffddf754446676476fffffffdffdfe",
  "fccce775577ffffff6744c765fff6fffffffdffff6fc45fe6cc46ecc44fe4d44c64ecf6eccccc66ef446fc",
  "ff5ffffdd7fc446e5e474g14/dddd6fc4e465df54f4c545f4dfffffffff7ffff74f6c5fec444d6d444f4cc",
  "f4c4d6cfeccdcec4c4f4c4f444cffffff7d444eg12/dddfddeffccd4e4cff4fff4c4c444c6eg10/7d5f7fc",
  "fd454f454446e544f445444447cf6ccdccc445f44g12/745444f474f6g12/efdccccedeec455f44fffffff",
  "6fff4g12/"]

/-- Packed bitset 1 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask1 : Nat := sunMask% [
  "g12/6c444f444f4f446cffcccccf4f4f4f4f444ffffddfffffff44647fffffffdddfdfffcccf46446f4f5f",
  "4f44444f445fffffffff5f5f7fcfccdccccccfeccccfcfccccccecfeccccfddddfdfcfccccdffddffccccc",
  "ccecfcffffffdddfddefccccdfddffefffeefcccccdddffdffffffdddffd4f4c54cffc4f6c4c4f4f4c4444",
  "6cf6ccccccf66f666f6e66dffddd74fc44g12/dddfdfefcccc464c64455f44ffffff445ff4ffffff5d5ff5",
  "4ff4f4c444ff6e66ff444ff4446cf6ccccfc444ff4ff4fffdffdfdfccffcccecfcffffffdddffdefccfc77",
  "77f7f55ff44444ff445ff4ffffff5d5ff5cfccdefcccfefddddfccccfeccecfedddddfcccfcecfccceffff",
  "fffcccfeeeeefeffffffdddfdfefcccececceeg12/ccdffeffffffdfdfffff4454f44444fffffff44444f4",
  "6cfffcccfcf44f44ffccccg13/46474fffffffddfddffccccf64464f55f44fffffff45ff4fffffffd5f754",
  "fc4f4c7c444ffc44f47c4f447ecffcfcccc77ff774fc44fdffdddffffff47e47fffffffdfdfdfeffccc47c",
  "46447df4447c444g12/5fdf754f445fc4444fffffff44444f446cffccccff4f4f4f4f444g13/44647fffff",
  "ffdfdfdfefcccf46446f455f4f44444f445g15/efccdde4444f6c444fffffff646cf7ffcccd64ff456f444",
  "5ffffddfccccd646475g12/efcccdg12/644445eeg10/7d5f756fe676e6e6666ee66f66f66666eef6eefef",
  "e66ef666fe666ffffff76e66666e676g12/efeeee66e66667ff66eeeeee77fff7ffffff7fff776f6e76f64",
  "c646e4c6f46fc64466cf6ceccec464f64ff4c6ffffdfd76fef6f66c74ffffffdfdffdefccecf64f64475f6",
  "446fc64575ff5ffffff5f5f75cfccfcfcccfceccfffccccfcccecfeccfcfccccfffcfccfcfffffffeeefee",
  "eeefeffffffdddffdefcffccefcfccddffcccccfcccdffcffffffdddffd4f44d4f4f4c46c44cf4444f4fff",
  "fffcccccd555fd54f44f4dfffddfcfcccf464f4ffffffdddfddefcccc4644e4455fcf4444c44f5ff4fffff",
  "f5dfffffff4f4f444f4fff5fff666f6f46ff6fcccfcf44ff4ff44fffffdfdf4f4f4f464f4g15/cfcf644f4",
  "f55ffff4f4fff45ff4fffffffd5ff54f4454c444446f444fcccfcc446ff6ffffff444f444f4f44dffdddff",
  "ffff446474ffffffdddfdfefcccc464f64455f44444445445ff4ffffff5d5f75cfccdcfccccfeccccfffff",
  "ffccecfeccccccffffffcffccffffffffcccccddfdfdffffffdfdfddefccfcceccfccddfccccccccccdffc",
  "ffffffdddffdcfccdccdcccceffeefcfcccccdecfecdcccccdcfcccffcccdffdddfdcccfcdecfcffffffdd",
  "dfddefcccccfccecefffeecdcccfcfdffcg12/6f6676eeeeeeeeeeef6666ff666ef6eeeeef666f66g13/66",
  "666666676g12/efeeee77f77767ff66efeeeef67ff6ffffff7ffff7ffecfccf64646e646f466ff4466cf6d",
  "ffdfd466f644f64f4dffdfd777575cefcfcg14/ecec466464cfffec466464g12/dffffdcfccdcffffff6c4",
  "44f44444c446ffecccccc444f4dffffffdffddd74444c55fffdffffffdddffdefcccc46446c4fff4d44444",
  "c445ffcffffff5dff7def6676e66666ef66ffe66666e66ef6eeeeeee66f66ef66f6fffffff6f667e666f7g",
  "14/eeeef77f7fe77ff6e66666ef7ff6g12/4f44d4c444c4ffffff4444c4446cf6ffffff444fc46f6fe6dff",
  "dddffffff4f64ffffffffdddfddefcccc5755f5ffffff4444c44f5ff4g14/447fccccecec446fc44464f46",
  "ff6fddffdc44f64df5575fffffff444f4c46474ffffffdfdffdefccfcc64464f55f64c44f64c4fff4fffff",
  "fdd5f75eff6f6c4f4f4ecf4ffc4f4f4c4ffffccfcfcc4fff4cff4f4fffffffcfcfcc4f4f4ffffffddfffdf",
  "ffcfccefcfffffffff4f4f4c4fff4ffffffdffff5cfccdcc44c446c4c4fffffff446cf6ccccfc444f444f4",
  "cf4dfffdd7f4c4444fc74g12/efccfc464c64455f44444f44cfdffcffffff5d5ff5dfcfdcdcccccfdddfff",
  "cccccdcecfeffddddfeeffedfccccdffdddfddddddcecfcffffffdddfddffcffcdeccecdddfccdcccccdcf",
  "ffcg12/6f44f6e544f66d444f654446656ff6edfcce6f4f466fff46fffddf754446656476fffffffdffdfe",
  "fccce775577ffffff65444765fff6fffffffdffff6fc45fe4c4446cc44f64c44464ecf6eccccc64cf446fc",
  "ff5ffffdd7fc44464e474g14/dddd6fc46465df44f4c445f4dfffffffff7fff774f445fcc444c6c444f4c4",
  "f4c4c6cfecccccc4c4f4c4f444cffffff7c444cg12/dddfddefcccd4e44ff4dff4c4c444c6eg10/5d5f7f4",
  "f5454f454446c544f445444447cf6ccdccc445f44g12/745444f474f4g12/efdccccedcec455f44fffffff",
  "4fff4g12/"]

/-- Packed bitset 2 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask2 : Nat := sunMask% [
  "g18/777fffe66fffefffefffffffeg17/66677g15/efefffffffef7f6feeffef667g27/eeg10/ceeffedff",
  "ffdffffffefcfedfffffffecffccceffcfffffffddfffefeffcffffffefffeefcffeffddg11/dffdg12/6e",
  "fe6f5fdfd5fefcf6dffdccffffffefeeeedffffdg18/dddfffefdcccffffff65dff6ffffffecdffcg24/7f",
  "7ffffdfffddfffffcefffcffffffffdfffdffffffcdffcecfffcfffffffddfffefdffcffffffff5fffffff",
  "ff755g33/dfddffddfdffdffdffffffffdfdddfffffffffdg15/dfdfdg26/ddg24/eeeg13/efefffefffcg",
  "29/4g10/ddfffeecfffffff7ffe4fffffff6fff4g11/dg10/77ffff7ffff7fffffdfffffdfdg15/dddffff",
  "fffff5g12/dffffddfffffffffdff5fffffdg17/dg25/dfdg14/effccg14/decg10/dfffffddcfffffffed",
  "dfefecdfefeeg23/efe6f6f7e6fffffffef7ef7g12/efdccdfffffdfddffd6c7c77g12/effeeg13/7ddf75",
  "eeg22/e7f7ef6ff76fffffffe7eff7g12/efffeefffffff7ffffe7e77eg16/eefffffff7ff77efffef77ff",
  "f7g139/efffeffffffddfffdceeffeceg23/eeffeeeeefeffffffdddfffefcfffffffffeffffcdddfffefd",
  "ffcg19/7f7ff6ef6ff7f77fffffffffeffeg20/efffef776feg12/effeeeffffffff7fefe6ffeeef7g262/",
  "efeffeefeffffffffecfffefeffeeg19/ccffefffdg26/edffeffcdffeecdffeffffffffdg15/efffeffff",
  "fffcdfffecfffdcffffffefffeedfffddffffffddg28/efffeedfdfffffdg21/effeefeefeef777ffff7fe",
  "f6eeffeg21/eff6g18/efffeeffffffe7ff66ffffeff6fff6g18/eff67g13/e66eg16/eefffffffff77f77",
  "eefeg16/eeffffffffeg42/efffff55ffff57ffffeg41/dffffffcg16/4fffff45g10/dg10/eef666eff6f",
  "ffffff7f7fff7effeeeffffffeffffeg10/77e7f6f7g17/eg11/7e6fff6g29/7g11/7ff6eg16/efeefffdg",
  "10/6cg13/dffeeccg17/4ff7ffcg24/ee7fffdf5ffffc6ffeg17/dfffffffc4ff6cc6f76ffffffdfdffdef",
  "cffcfffffffdff74fc5ff5edfff4fffffffd5g10/efffefff7ffd5f5f7c4fffffffdffffffffcffefcffff",
  "fffcfffcc4f7f4g15/efcg13/4fffcfffffdg18/efff6efe7f7fffffffcffdffceeffcffffffffcdfcdfff",
  "fd7f4ff445fd74g30/4e7f64g13/d5g10/efeeefffffffdddfddcg18/eeffdfffddfdfffdfceffcffffffd",
  "fdfdffffffeffffffdddfecfffffffcfffeg23/7ff7f7ffd5ff7ff7ff7ffffdg11/dfffffffff7f77ff7f7",
  "7g14/dfdg15/7ffffdg22/e6ffeeeeff6fffffddeceffefeffedffffffefcffdffffff7feffefdfffdg14/",
  "dfddffffff75fffcfffffff4dg24/66f6f766fdfdfdfff7efeg12/cfdcccffffff7f7f7eg18/effccfffff",
  "ff4ffffedffffd6g24/7f66f7f77ff5fd5fdd57cffdfffcdg18/755f7df575g27/5ff6dfffffff7g16/"]

/-- Packed bitset 3 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask3 : Nat := sunMask% [
  "g30/efffefffffffeg47/efffefffffffeeg60/cfeffffffffecffefffffefffffffddg57/effeefdfdfdd",
  "ffffffdfffecffffffefefeedffffdg18/dddg15/effffeffffffefdffdg36/dfffffcffffcffffffffdff",
  "fdffffffcdffcfefffefffffffddg17/dg11/dg33/dfdfffddffffdg25/dg47/dg46/efffcg29/eg10/ddg",
  "25/eg135/dg25/dg16/efffcg27/dg16/ddfeg40/eg26/efffeg12/dfefeg38/eeg32/eg241/ddffffdfff",
  "ffceg23/efffefefefeffffffdddg15/effffeffffffefdg27/effeg18/eg24/efffefeg36/eg269/eg12/",
  "dg29/ccffeg30/edffefffffffffdg27/eg11/ddffffcffffcffffffefffeeffffddg125/eg30/efffeeff",
  "fffffeg79/eg26/eg48/dfffffdg47/dg29/edg10/dg16/effeg14/effeffffffffeffffeg116/effeg15/",
  "eg13/dg29/dg24/efffffdffffffdg29/ceffefefffeffffffdffffdg13/dfffcffffffeg12/dg22/ddfff",
  "fddg35/efffeg78/dfffffdeeffcffffffffcffcdffffdffcffdfffffeg49/ddg157/dg110/dfffffeg12/",
  "cg11/eg34/dg11/edg57/cfffceg11/eg30/cffffeg42/dfdfffddg29/dg35/dffeg25/"]

/-- Packed bitset 4 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask4 : Nat := sunMask% [
  "g18/7f7g21/eg17/7f7g29/7feffeg66/cfeffffffffecffefefffefffffffddg22/effeg31/effeefdfdf",
  "ddffffffdffdecffffffefefeedffffdg18/dddg15/effffeffffffeedffcg42/cffffcffffffffdfffdff",
  "ffffcdffceefffefffffffddg17/dg11/dg33/dffdffffffffdffdg22/dg15/dfdfdg27/dg25/eg24/dg29",
  "/eg10/ddg17/5fffffffeg15/dg21/7g29/ddg10/7g28/dff5fffffdg17/dg42/efffcg27/dg16/ddfeffe",
  "ffefeg24/effef6ffeeg25/efffeffffffdfffffffe7ef7g32/dffdg24/efffef6ff7eg25/efffeeg15/7g",
  "36/effffff7g150/ddg10/ceg23/eeffeeefefeg24/effffeffffffeffffeg24/7ff7ff7f77g12/eg24/ef",
  "f76feg26/7fefffffefff7g262/effffeg18/efffeg19/ccffeg30/edg10/eedffeffffffffdg15/efffeg",
  "13/cfffdcffffffefffeedffffdg44/dfffffdg27/effeef7f7fffffffffefffeg24/6g40/effffff6g18/",
  "eg52/7effeg26/eg48/d5g10/eg41/dg23/effffff5g10/dg10/efffeffffefffffff7ffffffeffeeeffff",
  "ffeffffeg11/7g41/6g62/effeg29/dg23/cfffffcg30/df5g35/5ff7ff7ff7ffffffdfdg16/dfff5g11/5",
  "fffffffd7g10/eg10/ddf7g33/cfffeeef7feg31/efffeg24/eg23/ceeffcffffffffdfffdfffff7f4ff5e",
  "ffff6g31/efff4g13/d5g10/effeg37/dfffddfdfffdfefffeffffffdfdfdg13/dddffcfffffffeg143/ef",
  "fffefffffffffdffffffffeg10/efcfffffffff7g35/7dg11/edg145/efffffff5fd7fdffffffdfffcdg18",
  "/7dfffdg60/"]

/-- Packed bitset 5 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask5 : Nat := sunMask% [
  "g30/efffefffffffeg17/eg29/efffeg37/eeg21/dffffffefcfefffffffffcfffeefffefffffffddg15/e",
  "fffeefffffffddg11/dffdg12/efffeg12/7dfffecffffffefefefdffffdg18/ddg16/6dfffeffffffecff",
  "fcg31/dfffddfffffcffffcg12/dfffffffdffceefffefffffffddg17/dg10/ddg36/dffdffdffdffdg10/",
  "dfdfffffffffdg47/dg25/eg20/efffcg29/cg10/ddg16/ecfffffff6fff5g11/dg10/7fffff7ffff7ffff",
  "fdg23/dddfffffffff7g12/dg15/dff5g23/dg46/dg14/dg12/dg16/ddg34/efe6f6f7e6g25/eg10/dffff",
  "ff6e7e77g63/7eg31/efffeg16/77eg28/7g12/7g139/eg16/dfffffceg23/eeffeeefefeffffffdddg15/",
  "effffeffffffeffffeg27/6ffff7g13/eg24/eff76feg28/efffffffff7g262/efeffeeg49/dg26/edg10/",
  "ecdffeffffffffdg19/efffffffdfffffcfffdcffffffefffefffffddfffffffdg28/efffeeffffffffdg2",
  "1/effeefeefeef777ffffffff7eeffeg24/6g43/6fff6g18/eff67g15/7g17/eg11/7f77effeg26/eg42/e",
  "fffff55fffff7ffffeg41/dg29/45g10/dg10/eef667fff6fffffff7fffff7effeefffffffeg15/77eff6f",
  "7g98/effffffdg11/dg13/dg29/cg24/eeffffdf5fffff7g28/e4ff6cc7f76ffffffdfdffdg13/dfff5fff",
  "ffffdfff4fffffffd5g10/efffffff7ffffffffdffffffffdg21/cffffddg64/efff6ffe7f7g10/dffdfef",
  "fcffffffffdfffdffffdff4ff5cdfd74g49/d5g10/effeffffffffdddfddg23/dfffddfdfffdfcfffcffff",
  "ffdfdfdg13/dddffdfffffffcg27/7ffffffff7fffff7g29/7f77fffff7g61/6ffffeeffffffffddffffff",
  "fefffdffffffefefffffffff7feffefdfffdg24/75fffefffffff5dg24/66f6f766fdfdfdfff7g15/efffe",
  "fffffff7f7f7eg30/5ffffeffffff6g38/5fddf7dg26/757f7dfd75g27/7ff6ffffffff7g16/"]

/-- Packed bitset 6 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask6 : Nat := sunMask% [
  "g18/dfdfffceecffeeccffcfffffcfccfffffdffffffffcefeffffffffdfffffffcg23/dg11/dg16/eg12/",
  "effefdcffdffdfffffcffdfffffffdcffffceffeffffffffdffdffeffcg10/eefffffffddg11/dffdg12/e",
  "feeef5ffd7557fcf6fdedecf7ef66efeeffdffdfdg18/ddffffeffcccfffffff5fff5ffffff6ffffcfffff",
  "ffdfff5fffffffefefffffeg14/eefefeeffffeg17/eeefffeg12/effeg57/dfdffddfdfffdddffdfdg16/",
  "dddg45/ddfffffffffdfdg10/eefeeffffffff7df5f4ecfffcecfcf6fff4g20/6c74g10/ddffeefeffffff",
  "f57f44fffffff47ff4ffffffff7f7fffffffffee66ffff7ffff7ffffefffffeefeffff77g20/eeg17/eeg4",
  "4/7777ffffffff5775f557ffffdffff5f5f5fdfdfdg13/5d777fffffffffdfffffdfdffffffff55f5fffff",
  "ff757g21/e6fe6f6e766fffffff666ff7fffffff6ff45efccddffffddffcffd6c6477g12/efccddg30/7d5",
  "f75fffffff7f6eg13/e6eef6fffffff7ff77eg12/7f6767ee67eg12/effeeefffffff7ff67ffffff77fff7",
  "g10/77fffffffeeeee6e6eef57ffff666ef6ffffffdfdffdg11/dfffefeff7d75g12/efdcecffffffffdfe",
  "cfffffff75ff5ffffff5f7f7dfffffffeeefeeeg10/ceeefefcfffcg20/eefeeeeefeffffffdddffdg14/d",
  "ffcffffffecdg28/e66efff5dfdfffffffdcdcdf75fd5ffccfdffffddfffffffd64f5g14/dccdfffffffdf",
  "fcfffffffff5g10/dg11/676f7fff7fff7f7f7f66fffffeeffff7fffffeefffffffff7f6fffef6f7g15/ef",
  "ffffffff77g10/6fff7ffffffff7ff7ffffffe66fe66f6feffdfffd4c6ff6ffffff5f4fe4cfefffdffffdg",
  "18/dfdfffffcfecfffffff75fefffffff6d5ff4ffffff5f5ff5g12/eeeeffffffffeceffeg30/dffffdfff",
  "fffffdfddg13/ddfccffffffecdffcffffffdfdffdg12/efffefdfffddddfffffdffdcffcfcecfffffffff",
  "ddfdcffffdeffcg12/efefeg11/eeffffffffdffeg18/efeeeeeeeeefffffff66fef6eeeeef67fff6g13/7",
  "e6767f6776g12/efeeeeg19/6fff6g18/ef66feff77fff77ff7c76cffffffffcf6ff6cfeffdfffffff775f",
  "5cffcfcg14/eefeg11/dg18/dffffdg13/effeff5dfdff57ffffccfccf77fddg31/dfffdffcfccg10/cdff",
  "fffff45ffcfffffffdfffdffffffeef666eff6ffffff77f7fef7ffffffefff76eg12/7f677eef6f7g17/eg",
  "44/7ff7fffffffff7f7fcfef7fffffffefff4ffeffffffdfdffffffff75fffffffffddffdffeefeg20/5ff",
  "4g24/ee666fd75ffff46ff6ffffffd7df75fffdfffffffff555f7cc6474ffffffffdffdefcefcfffffff5f",
  "f64ffffffe4fff4ffffffdd5f7dfffffffefff6fff6ffdffdf5ceffffeffcfecefff4cffcfdfffffffffcg",
  "14/dffffdfffefcg18/eefffcg18/e66f66fe7f7fffffff646cffffcefcfeef67cfccfdffffffff4cf4fdf",
  "c74g12/efdffefffffffd5ff4ffffffefdffcg19/eefeeg12/dcfcfffffffffeeffeffcedddffdddfdddfd",
  "fceffcffffffdfdfddffcffcfffffffddfcdfffffffcfffeg19/7fff77f7f7fffffff777ff7ffffff7f7f7",
  "7g12/7f7f77ff7f7g37/77fff7g25/eef6ff7df5dfceffffcfffdf6ef4cffeffdffffffffcffefdef7cg14",
  "/dfdffffffff5ff5cfffffff5dg23/766f6f766f5fdf5fff7effeffeec4ffffceffeffffffff7f5f7eg18/",
  "effecdg11/effffff6g11/7fff7g13/7e776ffff57dd47cfeffffff567f4g13/75747dfc74feg15/cccfff",
  "ffff5ff4cfffffff6fffcg12/"]

/-- Packed bitset 7 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask7 : Nat := sunMask% [
  "g20/dffffffdffeffdffffffffeffdg14/eg19/eg23/dg28/eg17/deffdffffffffcffdffffffffcffffee",
  "ffeg14/effcg10/eefffffffddg11/dffdg12/efffef7ffff7fffff7ffffecffffffefefffdffffdg18/dd",
  "ffffefffccfffffffdg10/6ffffcg71/eeefffeg12/eg62/dffdffdfffffdg22/dg47/dg25/eefffffffff",
  "df5fffdfffcfdfcg27/cfcg10/ddfffefefffffffdffecfffffff4fff4g22/7fffff7ffff7g122/df7g15/",
  "dfffdg13/dd777g15/dfdffffffff55f5ffffffff57g21/e6ff6f6e7f6g25/effcfdfffffdffffff6e7e77",
  "g12/effeg45/7ffeg18/7g12/eg12/7ff76fff77eg16/eefffffff7ff77fffffff7fff7g10/77fffffffef",
  "feffeffeg47/7g29/effffffff7g14/7ffffffffefffeg12/dffffffcfffeg20/effeeeeefeffffffddg21",
  "/effffffeg31/7fffff5ffdg10/eg17/ddffffffff76fdg14/decdg10/cfffffffff5g147/eg11/dg19/ef",
  "ffdffffdg18/dfffffffcffcg20/dffdffffffffdffdg12/eeg46/dg30/dffcfffffffecdffeffffffffdg",
  "19/efffffffdffffffdffdcffffffcfffffffffddg40/eeffffffffdffeg18/efffeeeeffeg12/7eeffeg2",
  "4/7g18/efffeeg19/6fff6g18/eg19/7g17/eg11/7ff7effeg16/eeg51/efffff5dfffff7ffffefffeg37/",
  "dffffffdffeg19/45g10/dg135/7fffffffff7f7g20/eg32/dffeefeg23/cg24/eeffffd75fffff7ff7g25",
  "/75ff7cc6f76g11/dffcffcfffffff5fff5ffffffecfff4fffffffd5ffdfffffffefffeg18/effdfefffff",
  "ffffefdg33/efcg19/efffdg18/efff6efe7f7g15/effcffffffffdffdffffffff4ff4fdfd74g61/effeeg",
  "12/dffdg20/dfffddfddffdfceffcffffffdfffdffffffcfffffffddfcdfffffffcfffeg19/7fff77fff7f",
  "ffffffff7ff7g32/7f7g37/77g29/effffffffddfffffffcfffdffffffffeffdffffffffeffefdfffdg25/",
  "5fffcfffffff5g26/6f6f7f6fdfdfdfff7ffffffffdg18/7f7f7eg18/effecg12/effffff6g11/7g17/7f7",
  "f7ffff5fdg30/757f7dfd75g27/7ff6efffffff7fffeg12/"]

/-- Packed bitset 8 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask8 : Nat := sunMask% [
  "4c454566f767ffffff644745cf6547cccdcd4445c54ff545647d4d444ff54f454566677fdddfdf5445c5ff",
  "ffff454545cfcfcd4f5f6566f767d557454446446ef666ccf544f54444cf6446c444457555dd444f45ffff",
  "ff6f45f46666f6ffffffdddfdd444444ffffff4546444f4f44645f4455555fdddecc444ff4ffffffcedfce",
  "444f44ff6f46544f64e44fe4444f44446f4cffffff666f66777f7fdddffd644f44ffffff454ff44f4f454c",
  "5f44555ff555df44g12/cedccdfecccccfedceceecccceccecdecccccefcceeecfdceeeefeeefefeffdddd",
  "cedcccffffffcfccefcfffcccedfcfcfccccdfdddd5f5757ffffff5f55575f7557df755f5f55775f5ff75f",
  "55575f7f5f5f557f5f55577f777fdfdfdf7f77f7g16/5f5f5f575f555f5f5557ccdfcc6ff66e4c544444f4",
  "44ff7546f456444454f4ffffff4cfc4effffffcfdccc66767edddfdd44f444ffffffcddcecffffff44df44",
  "66f66655544c45c6546ffe764cdf746fe676cfe65655d7f545c7d444d65ff4fedc44cff444e6d47ee67edd",
  "dfdf44e65fffffff4fc6545fcf5454df5fcdfedf57d65c44467477f7774c564cffffffcf6646ff66c65f46",
  "c6444646fffffff4c7f4454644666e7edddfdd555755ffffff4546444f4f46445f4444f644f5f6f4cceccd",
  "66f6674c74454f664fcfe4474664f55464c7446445546c5dffffff666667g12/44e445g12/dfefcdffffff",
  "446445557555666666f6f66f6e7666666f6eeff666ffffffe666f666e666f66eeee6f77676666e66667fff",
  "fffff66e66ffffff6766776fef6ef67fe6666e767f7f7667ee6f66f66f6ef6ef66e66fefe66fffe6ef7ff7",
  "ffffffff66ef6feefffff6e66f66e6ffffffff6ffe6fffffffe7e76fffffffe6ff6f77f77f7ff66fccefce",
  "66f6664c56c664ff46cfe44f444466f666ffcefcfef57dff44cdf644466666667eddddff444446ffffff4f",
  "4446df5f57445f4655f5575554465f44f4ffffffff74545f4544ff64465f4d44df44c45fc4f45f6c5c5f45",
  "54ff446c7f6e7effffff5f5444ffffff7f444f5f4f447f5f44ffffff5f5444g120/4444f666f6f64c76f4f",
  "eeefecff6f66444ff4444f44444ff44fcfc5555f5g12/ddddfdf446f4ffffff6f66f64f4ff4445ff45444f",
  "f5556f444444c66f66e4c544cffffffcf744e66666ececcccffffff446c6c44455c44454fffffffffddddg",
  "12/45454cff4f4c445f6c55555df7d44cc44f44e6ff66cc5fc5c4ff54cfff56c4ff54fc4fc4c44f44c46f6",
  "cc64f54c44f44g12/e66f6fffffffcf4f44ff5f55f45f54e4cf44d55f445464646ff666ccd464545466cff",
  "4664c45644464e44454646c6c6cf445f4ffffff77777fdfdffd444f64ffffffcdccec4f4f64c45f64g14/e",
  "eefeff66fef7667ef6667ef666fef6667ff77ffef66f7fffe6fef6777efeeefef6f7fffffffefe6f7fffff",
  "fef6667ef6f67ffffffefe6e7ff76f7f44ff4f7ff77fe5f44f44444ff6446f66666f464c5f444f4fffffff",
  "ccdfcfffffff666fffdddddf44c44ffffffff4444ff6f44ff5f4cf4444ffdf454454f4467f666fdd44c554",
  "f44df75576776664544f44545446d6c4f4f455445444567767effdddd554444g12/4f4ff4455f44454f44d",
  "75454646544f7ff774c764566f666cf664f4f65544c64c444654f5d6c4fffffff44656476e67eddfddd446",
  "444ffffff4f64444f6f446f7f4c6e666f557444cccff4ffffffcc5fc4c44f44df6fc6d55f55d5dfd5f4ff4",
  "4f77f5dc64fd6c44f46e66f7edddfddc44f44ffffffc5ffc4cf4f44c45f64ffffffd55ff4ecfcfc66f6666",
  "df44464f4ffeff4566ff44464f4c4f4f4c4f4fc4c64ffd464f5646ff6fefdfddf64f46fffffff65f6447ff",
  "f5474ff446ff444f5f6f44c4df46fff66fc5544444545eff7665f4544f667e65555f5447d5c4f45d4c445c",
  "6f6677effffff644544ffffffcfcffc5fff44445f54444544f55f4fcccccceeffeeddddddcccccccfeceff",
  "fffffeeeeeeffffffccecccddddddfccecceeeffedfdddfccccccffffffcdccccdfdfddccdfccffffffddd",
  "ccc67766ee7f6666f7666677666ef766f6776666776e6677e66677e6e6777766f7666g12/677676g12/ef7",
  "f66677f6ffffeee7ff76e46cc5c67f6feeedddc46445ecf645e46645c5755dd464e5dffffff46455c57555",
  "d6666ffdfdddd46445effffff57f65c4f4f5c465f5c4e465c57545c465444ffffff6e5444cedccfcf74464",
  "654e546d4c4465444467c4f467f54ffffff6e767edfdddd467444ffffff475df44f5f44667f6746544477f",
  "66f5564fcf7f66e5d754c5fe44cdf644effffff7d64cf557d5d556f4c55657d55644e77667eddfddd5f644",
  "effffff55e44c5f6f4cd7ff4cfdecccffffff"]

/-- Packed bitset 9 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask9 : Nat := sunMask% [
  "44454566f767ffffff444545cf6547cccdcd4445c54ff545446d4d444ff54f454566677fdddfdd444545ff",
  "ffff454545cfcfcd4f5f4566f76755554544444466f6664cf444f44444cf64464444445555d5444f45ffff",
  "ff4f45f46666f6ffffffdddfdd444444ffffff4544444f4f44445f4455555fdddccc444ff4ffffffccdfcc",
  "444f44ff6f46444f44444fc4444f44446f4cffffff666f66777f7fdddfdd444f44ffffff454ff44f4f4544",
  "5f44555ff5555f44g12/cedcccfecccccfeccececcccceccccceccccceeccccecddceeeeeeeeeefedfdddd",
  "ceccccffffffcfcccfcfffcccedfcfcfccccdfdddd5f5557ffffff5f55575f5557df755f5f55575f5fd75f",
  "55575f7d5f5f555f5f55577f777fdfdfdf7f77f7g14/5f5f5f5f575f555f5f5557ccdfcc6ff6664c544444",
  "f444ff7446f454444454f4ffffff447c4cffffffcfdccc66767edddfdd44f444ffffffcddcccffffff445f",
  "4466766655544444c6546ff6764cdf546fe676cfe65655d7f544c6d444c65ff4fe5c44cff444c65466e67e",
  "dddfdd44c65fffffff4fc6544fcf5444df5fccfedf55d65444464477f7774c5644ffffffcf6646ff46444f",
  "46c4444644fffffff447f444464466667edddfdd555755ffffff4546444f4f44445f4444f644f5f6f4ccec",
  "cd66f6674c74454f644fcf64474464f54464c5446445446c4dffffff666667g12/446445g12/cfefcdffff",
  "ff446445557555666666f6f6666e7666666f66eff666ffffff6666e6666666f66e6e66f77666666666667f",
  "fffffff66666ffffff6766676f6f66667f66666666777f6666e66f66f66f6ef66f66e66fefe66fffe66f77",
  "f7ffffffff66ef6feefffff6e66f66e6ffffffff6fe66fffffff67e66fffffff66ff6f77f77f7ff66fcccf",
  "ce66f6664c544644ff46cf644f444446f666ffccfcfef57dff4445f644444666667edddddf444446ffffff",
  "4f44465f5f57445f4655f5575554465f44f4ffffffff54445f4444ff64465f44445f44c45f44f45f6c4c5f",
  "4554ff44447f667effffff5f4444ffffff5f444f5f4f445f5f44ffffff5f5444g120/4444f466f6f64c54f",
  "4feeefecff4f64444ff4444f44444ff44fcfc5555f5g12/ddddfdf444f4ffffff6f66f64f4ff4445ff4444",
  "4ff5554f444444c66f66e4c544cffffffcf644e66666eccccccffffff446c4c44455c44444fffffffdfddd",
  "dg12/45444cff4f4c445f4c55555df5544cc44f44e6ff66cc5f44c4ff44cfff46c4ff44f44fc4c44f44c46",
  "f4cc44f54c44f44g12/e66f6fffffffcf4f44ff5f55f45f44c44f44d55f444444646ff6664c5464444464c",
  "ff4664444644444e4444464446c6cf44574ffffff77777fdfdffd444f64ffffffcdccec4f4f64445f64g14",
  "/eeefeff667ef7667ef6667ef666fef6667ff77f7ef66f7fffe6fef6777efeeefef6f7fffffffef66f7fff",
  "fffef6667ef6f67ffffffef6667ff76f7f44ff4f7f777fc5f44f44444ff6446f66666f444c5f444f4fffff",
  "ffccddcfffffff666fffdddddf44444ffffffff4444ff4f44ff5f44f4444ff5f444454f4467f666fd54444",
  "54f44df75576766664544f4454444456c4f4f455445444567667edddddd454444g12/4f4ff4455f44454f4",
  "4555444446444f7ff774c744466f666cf644f4f64444464c444644f446c4fffffff44644466667eddfddd4",
  "46444ffffff4f64444f6f444f7f4466666f557444c44ff4ffffffcc5f44c44f44cf6f46d55f55d55fd5f4f",
  "f44f57f5dc44f54c44f44e66f7edddfddc44f44ffffffc5ff44cf4f44c45f44ffffffd55ff4ecfcfc66f66",
  "66cf44464f4ffeff4466ff44464f4c4f4f444f4fc4c64ff5464f4446ff67efdfddd64f44fffffff65f4446",
  "fff4464ff446ff44475f4f44445f46fff66fc5544444544eff7664f4544f667e65555f5446d4c4f4554444",
  "544f6677effffff444544ffffffcfcffc4fff44445f44444544f55f4fcccccceefeeeddddddcccccccfecc",
  "fffffffeeeeeeffffffccecccddddddfccccceeeffedfddddccccccffffffcdccccdfdfddccdfccffffffd",
  "ddccc67766667f6666f7666677666ef766f6776666776e6677666677e6e677776677666g12/677666g12/6",
  "f7f66677f6ffffeee77f66646445c66f67ecedcdc46445ccf645e46445c5755dd46445dffffff46455c575",
  "55d6666ffdfdddd46445cffffff47f45c4f4f5c465f5c46445c57545c465444ffffff4e5444cedccfcf744",
  "64654454654c4465444467c4f465f54ffffff66767edfdddd465444ffffff4754f44f5f44667f674654447",
  "7f66f5564fcf7f66e5d744c5f644cdf644effffff5564cf55755d556f4c55655d55644c77667eddfddd5f6",
  "44cffffff55644c5f6f4c55ff4cfdecccffffff"]

/-- Packed bitset 10 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask10 : Nat := sunMask% [
  "ffffffefff6fffffff7f577g13/cfcdcfcffddfefffcf5fcfff6ff77fff677g19/ef776fffcfcg15/dg15/",
  "efffeg13/dfffffffdfffefcfefffffffffcffeeffffeffffffffdg15/cfdfeeffefefffdg11/dg15/efff",
  "efdfdfddffffffdfffecffdfecefefee4fff6cg14/7f7fdfdg15/4f5ffcffff77efdffcffffffffdffdg12",
  "/efffeffffffdffffffcffffcefffeeffdfeedfffffffdffceffffeffffffffdg15/cfdfefffffffefdg11",
  "/dg18/7ff5f75d7ffffffdfddffdfdg15/5f5fff5ff5f7ff77ffdfdfdg25/7f5g24/eeeg23/cfffefcffff",
  "fffffeg13/cg10/dg30/dg11/dg10/7fffff7ffff77g17/dg11/ddfffffffff7g10/dfdg15/d7f5ffffddg",
  "14/d7fdg38/dfffffffdg16/7f5ff7f7fffdffdg14/dffdffff57ff7ff5g21/6676f766g22/ccfeffcef7f",
  "ff5dffffff6ff677g35/dg27/6effff66g25/effeeefffeeeffffff7ff67eg27/67ffffffefffff7g154/d",
  "fffffffdfdg18/dffdfdg35/ddg41/6ff7f77g10/efffffeeeeffffff7g10/efff6feg24/7f7eefffffeff",
  "f7g11/77g133/eeg19/efffefeffcffcfffeffffcffdffdg41/dffdffdffffffffdffdfffffffffeffeg17",
  "/effffeg20/cffceffdg10/dffdg12/effdfcffcffceffffcffffffffddfdg23/7ffffffcfffdcffdfcccf",
  "dfeecfff7fff7f76ffff7g25/df5f64ff5f5fff5ff6g10/7g13/effeef7f77ffffffffefffefefefeeeffe",
  "feg20/777g19/effeeeffefeefffff6g18/effe7g34/efffffe7fffff77eg29/efff77ffff77g29/7ff7ff",
  "fff5ff7g11/eg59/6ffeff6ff5g14/7ffffffeff666fff6ffffff77ffffffeffeeeeffcfecffdfeeffc6fd",
  "fff76cff4g11/ddg24/6g15/dg134/efffffdf5ff7g12/dfdffffffffeffffffdf4ff6cfff76ffff7fdfdg",
  "20/6ff4ffefffff6ffffffff5fffffffffeffff67fffff7ff5ffffffffeffdfeg11/efffdfefffffe6ff5f",
  "6g35/e7ffff7g18/efff6eff7f7g13/dfcffcffefeedfddff4fff5f5f4ff5cffdf6g34/44g14/5f7ffffff",
  "fefffeeffffffdfddddg12/efeefeffffffcffffcfffffdfffffcffffffdfdddg13/cffcfcffffffeg13/d",
  "dfdg126/efffffefffff7fff5fffffffffefffffffffefefdfffffff7g35/7g13/7g11/7g132/66effffef",
  "5ff5ddg15/dcfdfffdfffffff5f7ffdffffffff777g36/cg12/"]

/-- Packed bitset 11 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask11 : Nat := sunMask% [
  "g18/7f7g47/77g22/7fffffeg65/dg11/cfffeg13/dg15/efdfffffefffffdg27/efffffdfffdfffffffdf",
  "fffcg12/7ffffdg18/dfdg15/effffefffff7efdffcg35/dffffffcffffcffffffffdfffdfffffffdffdef",
  "fffeffffffffdg15/dg11/efdg33/5f7dffffffffdg23/5f5fffdfffffff77ffdfdfdg25/7f5g24/eg25/d",
  "g15/eg13/eg10/dg30/dg11/dg52/dg21/dfdg15/dff5fffffdg17/dg46/dg27/dg17/dg36/6f7fff6g37/",
  "dg11/7g35/dg27/7fffff7g85/efffff7g162/dg23/dfdg78/7ff7f7g27/7g10/efffffeg26/7g11/7g267",
  "/eg17/effffeg20/cffeeg13/dg15/eg11/effffeffffffffdg33/cfffdcg12/dg10/eg35/effdfffffdg2",
  "7/effeff7f7fffffffffeg59/effffeg11/6g71/7g80/5g77/efffff5g21/eff7fffffefffffff7ffffffe",
  "ffffeg23/6g41/6g150/efffffdf5g33/df4ff6cffff6ffffffdfdg20/6g11/6ffffffff5fffffffffefff",
  "ff7fffff7ffdg37/eeffffeg35/eg24/efffffff7g15/dfeffcffffffffdfff5fffff5f4ff5cffff6g35/4",
  "g14/5g51/dffffdfffffdfffffcffffffdfdfdg13/dffffcg156/efffff7fffdg31/7g35/7g25/7g132/6f",
  "fffffff5ffffdg18/dfffdfffffff5ffffdffffffff7g38/eg12/"]

/-- Packed bitset 12 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask12 : Nat := sunMask% [
  "g42/eg17/eg33/efffffeg31/efffeg25/efcg11/cfffeg13/dg17/dfefffffffffdg11/dg15/efffeg13/",
  "dfffecffffffefefffdffffdg18/dfdg15/7fdffcffffffefdffcg35/dffffffcffffcg12/dfffffffdffc",
  "effffeffffffffdg17/dg11/dg36/5f7ffffffdffdg20/7f5fff5ff5f7ff77ffdfdfdg27/5g25/eg24/cg2",
  "9/cg10/dg30/dg11/dg21/7g41/7g10/dfdg15/d7f5fffffdg14/dffdg46/dg27/dg17/dg36/6e76f7feg2",
  "5/effcfffffffdffffff6ff6f7g35/dg27/7eg31/eg20/7feg35/efffff7g162/dg62/dg46/77g41/6feg2",
  "6/7eefffffefff7g147/eg19/eg11/cffffffffdg47/dffdffdffffffffdffdfffffffffeffeg61/dg18/d",
  "ffffdffeeffffeffffffffdg33/cfffdcffffffcfffffdg10/eg34/eeffdfffffdffeg24/efffef7f77fff",
  "fffffefffefffffffeg25/77g30/effffff6g71/7g80/5ff7g11/eg59/efffff7ff5g14/7ffffffeff6e7g",
  "11/7ffffffeffeeeffffffeg16/6eff6g37/6g150/efffffdf5ff7g32/4ff6cffff6ffffffdfdg20/7g11/",
  "6ffffffff5fffffffffeg26/dg25/efff5g37/eg24/efffefff7g15/dfeffcffffffdfdfffffffdfff4ff5",
  "fffdf6g34/e4g14/5g13/efffffffffddfdg24/dffffdfffffdfffffcffffffdfdfdg13/dffcfcg156/eff",
  "fffffffdfffffffffefffffffffefefdfffffff7g35/7g158/6eg10/5ddg30/7f7ffdffffffff77g37/eg1",
  "2/"]

/-- Packed bitset 13 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask13 : Nat := sunMask% [
  "ffffffeg29/efcfdfffffffefffdfffcfffefffffff67g22/7fffffcg33/eg25/dfffffdg11/cfffeg13/d",
  "g15/efdfffffefffffdg27/eg17/dffffcfffffeffffff6ffffcg14/7fffdfdg15/effffefffff7efdffcg",
  "24/eg17/cffffceffffeffffffdg10/deffffeffffffffdg15/cg11/efdg11/dg33/dfdg21/5f5g11/7fff",
  "dfdfdg52/eg25/dfffefcg34/dg30/dg52/dg11/ddg20/dfdg15/dffffffffdg56/dfffffffdg18/dfffff",
  "fffdg17/dffdg33/6f7g27/edg11/dg12/7g324/dfdg21/dg37/dg66/efeffffff7g16/eg26/7g11/7g11/",
  "7g273/effffeg20/cffeg14/dg15/effffeffffffeffffeg42/cfffdcffdfdcdfdfffcfffffff7ff7g32/7",
  "ff6ff5ffffffff6g24/eg17/efffffeffffeg48/effffeg11/6g71/7g35/7g150/eff7g20/effffeffffff",
  "dfffffeg11/eg40/6g150/eg23/dfdg15/df4ffeeffff6g29/6g11/6ffffffff5g110/7g18/eg23/dffffc",
  "fffffedfffff4fffff5ffff5fffff6g35/4g24/eg29/efeefeffffffcffffcfffffdfffffcffffffdfdfdg",
  "13/dffffdffffffeg149/eg33/dfffffff7g35/7g25/7g132/7g30/dfdfffdfffffff5ffffdffffffff77g",
  "50/"]

/-- Packed bitset 14 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask14 : Nat := sunMask% [
  "ffffffefffeg25/efcfcfffffdfffffff7fefffefffffff677g22/76fffffeg15/dg33/dfffffffdfffffd",
  "g11/dg17/dg17/dg11/dg27/efffeg13/dfffecffffeeffffff6ffffcg14/7fffdfdg20/effffffefdffcf",
  "fffffffdg15/efffeg13/cffffcefffeeffffffdg10/ceffffeffffffffdg19/efffffffffdg11/dg33/df",
  "dfffdfdg15/5f5g11/7fffdfdg55/eeg27/efefffffffffeg24/dg59/7g36/dg20/dfdg15/d7g22/dg41/d",
  "fffffffdg18/7ff7f7fffdffdg23/7g27/6efffff6g22/ecg349/dg23/dg103/eeefffffff7g16/eg24/7f",
  "7eefffffefff7g11/7g255/eg17/effffeg38/dffdg17/cfffffeeffffcg42/cfffdcffffcedfffffcg46/",
  "eg11/eg28/eg17/efffffeeg27/77g36/6g70/77g34/7fffff7g148/eeeg18/efffeeeffefedfffffeg11/",
  "eg40/eg150/eg23/dfdg15/df4ffeeffff6g29/eff7ffffffff6ffffffff5g33/effffeg23/eg41/efffff",
  "7g18/effffeg18/dffffcfffffedg11/5g10/6g35/6g28/eeg26/eefeffffffdffffcfffffdg12/dfdfdg1",
  "3/dffeg158/eg33/dfffffff7g35/7g25/7g132/6efffffeg23/cfdfffdfffffff5f7ffdffffffff777g36",
  "/cg12/"]

/-- Packed bitset 15 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask15 : Nat := sunMask% [
  "ffffffeff76fffffff6ecf7fffffffeecfcf6fc7cfefffdfffffff7fdfff6fc7dffff77ffffffffeefcfff",
  "ffff7ff74fefffef7fdg13/6fddfffdffffffeeffeeffffffcfeffecccfedffdfffeccffdffffffffcfffe",
  "eeffefffffffdfffdeceffdfffffffdcfefffffffecdffcffffffdddfecdfdff5ffffffefffef67ef67ffe",
  "ff6ddcfecf7efe6cdcfddddfffdg13/7ff7fddffffedffcdffffff55cffcffffff6fdff4ffffffd5df64g1",
  "2/efffeffedfccffffffcffffceeffeeffffffdg10/eeefffeg11/deedffdffffffffdfefffffffffdffff",
  "fffffdfdffdg12/7fff77fff7f7dfffffdfdfff5fdff7g12/7fd7ff5fd7f7fff77fdg31/dfffffffffdfdf",
  "77ddffdfffffee7effe6d4fe66fffffffcfefe56fef6ffffffddg10/dffedef7fe7fddffdffcfeffffffff",
  "ddfefeffffff74fff6ffffffd5ff6e5ff7fdeffe7f7fff777ff676efefffdddffdffdfd5g12/7ddff754e7",
  "dfffe67fddffdfeceedfffffffffc6fcffff777g11/d7df7c5dd775f7f777g12/dffff7ffffdf5fd7d7ddd",
  "fdfffffffffd7f555d7d7ffff7fddfffdfddfddffffff75df5d7fff7775fff5fffffff7fff5ddffdde6f6e",
  "76eff67g18/56e6cfcdeeddddfffdffffff66e6f7g12/eceeddg16/eg13/d5ff75fffffff7f6effffffffe",
  "efeeeffff6fffffff7f7f7eeeefffffffff7f77676f6feffeefffffffffeeeefffffff77f67f6ffffef6ff",
  "f7g10/7e77ff7ffffe6f7effff66fe6fffeg34/6eeffffeeffffffffeffefffffffff7ef6ffffffff7g14/",
  "6g25/dfffffddg10/dg12/dffffdg11/ddg16/dg23/ddffffffd7f5g14/c7e5g14/c6c4fffefdfffffdfff",
  "fffffc6fcffeeg10/decdfffffffff6cfffffe6ffdg11/dfe4g120/55dfffe6fff66efff6feeffedffff6f",
  "cefff46eff4fccfffddfffdffdff5g12/ddfffffecffdg12/6ffff664dff4ffffffd5dff4fdffddfefeefe",
  "efffeffffffeffffeffffffcececdg18/dddfdg11/ddg12/ddcfccffffeeecdffcffffffffdfecdddffdg1",
  "0/efcfffdcdfffffccffdcffcfceccffddddffffffcffcffeffeg12/eeefefffffffffefeeffffffffdffe",
  "fffffffddfec77f775ffffffeeffee76d66feffff6eecfef67f7e4eedefdfffffdf7c7f4fffffff7f77fff",
  "fffdeecfeg13/6fff66f6fff4g22/7fffff77fff777g33/777g10/7g22/7ffffff7g18/7f5dffdf7fffffe",
  "ffe7f4d6c7fffff7fefeeff6f7d5fcdffdg19/7f6fffdffddfcdecdffffffffdfcdfffff7ffdffdg11/7g2",
  "41/ddff7ffffffeefff6d4cff4dfeff6ffffffd7dff5fcfffdfffffff7cff6c4cff6f7fffffffffdfccffd",
  "ffffffd5ffffeffffff4fff4fffffff5dff4fdfffdeef6f6fffff6ffffffefffffeffefefffffffcfefdff",
  "fffffdfffcfdf7fffff6fffdffffecfeg11/6fefffff6fdfff5g12/5fdff5efff66ffff7effef45efffffd",
  "fcffcffefe6dfdffdfffffdffcff6ffffd6ffef7g19/dfcffe7fff66efdffcffffffffdf7fffffffeeffee",
  "g12/cg11/eeeeeeffffffddfffdfddffdfccfdfffffffdfffdffccfcdffffffddcecfffffffecdffcfffff",
  "fddfffdfffffff7ff77ffffff77ff7g18/7g18/7ffff7g34/7f77g20/dde7ffffeefffe76ff5effeffefee",
  "fdd77ffddfeffddffffff7feffef7ffddf7efffffffffeeg10/77ff5e7fff7g140/5f7fdf7f66effffeeff",
  "f64cg15/6cfdfffddfdffff7ff7fd55f6def7f67g10/ecfffffff55f64c7fff7ff7fffcg12/"]

/-- Packed bitset 16 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask16 : Nat := sunMask% [
  "g20/dg21/efffdfffffffffdfffeg33/eg37/efffefffffffefeffefffffdffffffefcffdffffffffcfffe",
  "ffffeg26/dfefffffffffdffdffffffffdffdg12/efffef7fff77fffff6dfefecg12/dffffdg16/7fdg17/",
  "5ffffcffffff6ffff4g11/dg23/dffffffcffffcg12/dg10/eeffffeg11/dg14/dg11/dg11/dg24/7f7dff",
  "fffdfdg21/7fdfff5ff7f7fff7g34/dg25/eeg11/7g11/eg27/efeffff7fffffdg41/7g11/7fffff7ffff7",
  "7g36/7g33/7g50/dg17/dfffdg13/dff7ffffff7g21/df7g35/e76fff6g25/effefffffffdffffff6ff6f7",
  "g64/eg13/effffeg12/effeg14/7ff6feg24/7ff67g12/7g10/7g11/6g15/eg41/eg49/7g25/dfffffdg29",
  "/dg11/dg68/7g31/dfffffffff6fdffeg24/6efffffffffdg141/effffeeg11/dffffeg14/efffdffffdg1",
  "8/dg31/dffdffffffffdffdg12/eg11/effffeg47/dg14/dffcffffffeffffcffffffffdffdg16/efdfffd",
  "ddfffffcfffdcffffffcfffffdg10/eg34/eeffffffffdffeg24/efffeffff7fffffff6efefefffffffeg1",
  "6/7fffffffff77g36/6g148/efffdfd7fffff7ffffeg42/dg16/edffffffffdffdg11/7g252/efffffdfdf",
  "f7ffeff6g26/cff6cffff6g41/6ffffffffdfffffffffeffffeg12/efffffeffffeg11/dg15/7g43/5g18/",
  "efff6effff7fffffffefffffdfcffcffffffdfdffdfffffdffcff7fffff6ffeg47/dg13/eeg12/dg23/dff",
  "ffdfffffdg12/dfffdg13/dffeg36/77g48/7ffff7g36/7g23/efffffefffff7fff5fffeffeffeffdg10/d",
  "dffffff7ffffefffffdg24/7fff7eg160/effff7ddg30/7ffffdfffffffff77g19/7ff66eg11/cg12/"]

/-- Packed bitset 17 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask17 : Nat := sunMask% [
  "g18/eeeg11/dfffefcfffeg13/dfffeg19/eg23/dg39/efeffefddffdffffffefcffdffffffffdfffeeeff",
  "eg11/defeffdfffffffddfeffffffffddg11/dffdg18/6fef67fffff6fdfffdf7efe7ffffffdg18/7ffffd",
  "dffffefffcdg11/cffffff6ffffcfffffffdfff5g23/eg11/defffeeg18/effffeg11/dffdg11/dfefffff",
  "ffffdg11/dg24/7f7dfffffffdfff5fdff7g14/dfffdg55/dg13/eefffffffffef6fffffffdfffff6fff6g",
  "21/edef7fe7ffdffdffffefffffffffdfffefffffff4fffefffffffdff7g11/7fffff7ffff77g18/7g51/7",
  "ffffffff7g24/7ff7g13/dg11/5fdfdfdfdfdfffffffffdfffddffdfffff7g11/dffffffff7ff7fffffff7",
  "5g22/eeffe77fff7g20/eefcfefeeffdffffdffffffeeeeg14/effeddg30/ddff75fffffff7ffeffffffff",
  "eeffeeffff6fffffff7fff7effefffffffff7ff77fefefeg14/eeeffffffff7f67ffffffff6g14/7g11/ef",
  "7fffff7ffeefffeg41/eg12/eg12/6g23/7g25/dffffffdg28/dg11/ddg66/eg17/cfe5fffefdfffffdfff",
  "fffffeefdffeeg10/decdfffffffff6cfffffffffdg11/dff5g126/e6fff67ffffffeeffefffff6ffffff4",
  "eeff6ffefffdffffdg18/ddffffffcffdg18/64dffeffffffdfdff5g24/effffeg30/dfffdg11/ddg13/df",
  "ffcffffffecfffcg11/dg18/effffedffffffdffddffcffecg13/dffdffeffeg12/efefeg11/eeffffffff",
  "dg39/effff6ffffff67ffe6g13/7fff7fffffff7f77g32/6fffeg151/7f7f7fffff7fffffff7ffd5g25/7f",
  "efffffffdffdefdffffffffdfcdffffffffdffdg11/7g259/6eff6dfeff6ffffffdfdff5g13/7dff7dceff",
  "ff7g12/cffdfffffff5g11/4fffefffffffddffdffffffeefff6g12/eg20/efdg21/6g11/eg25/dg18/eff",
  "f66ffff7fffffffefffffffdffdffefe6dfdffdfffffdffdfffffffdeffef7g21/dffeffffffefdffcg19/",
  "effeeg25/eeffeffffffdffffdffdffdfcefffffffffdfffdfffeffdffffffffdecffffffffcfffeffffff",
  "ddg11/7ff77ffffff77ff7g18/7g60/77g35/6fffeffeffeffffddf7ffddffffddg20/eg22/7ff5eg165/7",
  "7g17/dg19/ddffdff7f7g12/dffffffff7f77ffffffff7fffdg12/"]

/-- Packed bitset 18 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask18 : Nat := sunMask% [
  "ffffffeff76g25/efcfcfffffdg13/6ffffffff77g19/7ff76g49/dfffffdffffdffdfffffdg11/dg35/dg",
  "11/dffdg24/efffefffffffffeff6dfcfecffefe7ffffffdffffdg16/7fdg17/5ffffcffffff6fdff4ffff",
  "ffffdf75g12/efffeg13/cffffcefffeeg18/effffeg11/dg16/efffffffffdg11/dg27/dfffffdfdfff5f",
  "dg17/dfff5ff7f7ffffffdg31/dg25/ee7ffff6g17/e5ffef6g27/e7fdfffdg41/7g17/77g38/dffffff7f",
  "fffffffdfffdg15/d7g22/df7dg24/dg11/dfdfdfdfffdfffffffffdffddff7ffffff7ffffffdg23/7ffff",
  "f5g11/5fffffffff6ef6fff6g19/5ffecfffffffdg11/6ff6g186/7g107/7g25/dfffffdg11/dg17/dg29/",
  "dg67/ceeg12/dfffffffff6fcg27/6g10/dg11/dff5g126/effffeeffffeg14/efffefeffeffdffffffffd",
  "ffdffdg42/efdffcffffffffdffdfffffffffeffeffffeffffffeffffeg47/dg12/dfdffcfffffeeffffcg",
  "36/dfffffcfffdcffdffedfffffdg46/effffffffdg31/eeg11/6ffefefffffe6g27/77g36/6g148/e7g11",
  "/7ffffefffffd5g34/ddg16/edfffff7ffdffdg264/effff6ffffffdffff6ffffffdfdff7g14/dfffcg46/",
  "6ffffffffdfffffffffeffff6fffff7ffffffefffffeg28/dfff7g37/7fffff5g18/effff6g12/efffffdf",
  "dffcfffff6dfdg11/dffffffff6g35/7g14/dfffffffffefffeeg12/eg11/efeefeffffffdffffdfffffdg",
  "12/dfffdg13/dffeffffffffeg27/77g29/7g18/7ffff7g36/7g23/efffffeffffeffffffffeffeffeffd7",
  "fffffffffdg21/eg21/7fff7effff7g148/77g29/dfdfffdg12/dfffffffff7g37/dg12/"]

/-- Packed bitset 19 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask19 : Nat := sunMask% [
  "g36/efefffeg17/eg19/eg39/dffffdffffffefffeeffffffdfffffffdffdffffffeffffdffffffffdfffe",
  "ffffeg11/defeffdffffffffcfefffffffefdffcffffffdffffdffdff5ffffffefffeg12/6ffdffdg12/dg",
  "23/dfffffefffcdg11/cffffffefdff4g10/77g35/deffffeg18/effffeg11/dffdg23/dg39/dfffffffdf",
  "ff5fdg17/dfffdfffffffff7g47/77dfffffffffee7ffff6g18/5ffef6ffffffdg14/edefffe7fdfffdfff",
  "feg32/dfff7f5ff7fdg10/77g38/dfffffffdfffe67fdfffdfefeedfffffffffc6fcfffff77g11/dffffdd",
  "fd775ffff7g13/dffff7ffffdfdfd7dfdfffdfffffffffdffdg10/7fdffffdffffddg10/7ffffff7fffff5",
  "g22/ef6fff6g19/5feecfeffeffdg11/effeg14/effedg31/dfff7g11/eg13/effff6fffffffff7ffeffeg",
  "17/efefffeg10/efeg10/67ffffffeg16/7f7fff7fffff6f7g13/eg41/eg23/ef7g23/7g25/dg17/dg17/d",
  "g11/dg49/d7fdg32/c6e4fffefdfffffdfffffffffefcffeeg10/decdfffffffff6g10/dg14/5g120/5g10",
  "/77ffff7g11/7ffffff5ffff7ffffffdffffdffdffdg20/dffdg17/77ffff7ffffffdffffdfffffdffffff",
  "effffeffffffeffffeg30/dfffdg11/ddg14/effcfffffeeffffcg12/dfdg21/dfffffffffddffcffeeg13",
  "/dg21/efefeg11/eeffffffffdg20/dg10/eeg11/effdfffffffecfffefdfffffdg23/dffffeg18/efffff",
  "cg148/eg22/7dg28/6g10/deg10/dfcfffffffffdg257/dff7ffffffeffffeffffffdfeff6ffffffdfdff7",
  "g14/dfffcg19/cg26/6g11/7fffffdeffff6fffff7ffffffeg20/efdg11/dfffffffff6ffffffffeffeg11",
  "/6fefffff7fffff5g12/5fdffdeffff6fffffeffffffefffffffdffdfffff6dffffdfffffdffdffffffffe",
  "g35/7ffdffdg18/efffeeg24/efeeeeffffffdffffdfffffdg12/dfffdfffcfedfffffffffedfffffffeff",
  "ffcffffffdg15/77g29/7g58/7f7g21/ddffffffeffffeffffffffeffeffffdd7fffddffffddg20/eg25/5",
  "fffff7g149/7g28/7dfdfffddg12/dfffdffff7g12/dg17/7ffffffdg12/"]

/-- Packed bitset 20 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask20 : Nat := sunMask% [
  "ffffff6ff7g28/dfdfffffdfefffff7f6fffffff4f6ff77g19/6f676fffcfcg15/5f5g133/efffeg13/5f5",
  "fe4ff7ff7ffffff6ffffcg12/7fffffdfdffdg12/effffeffffd5efdfccffffffffdfd7g12/cfdfeg13/cf",
  "fffcg12/dg10/efffffeffffffffdg15/cfffefffffffefdg11/dg15/5f5g15/5f5ff75f5g15/5f57fffff",
  "f5fffff7fdfdfdg23/5g25/effefe4g21/dddffffdffffffeffefeg11/deg35/efffcdg24/dfdf7g22/7ff",
  "dfd7dffffffddfdff7ffffdffff77fdfffdg15/d77fffdfddffff5fffffffffdfdg13/cf5g21/df5fffdfd",
  "g20/cefffffdfdffdg12/efeffefffff6g17/7fffffffff6ffffffeg23/dg10/eg12/6g35/dg175/7ff7ff",
  "ffffff7g15/7f7ff7g23/7g24/7g10/7ff5g17/5g11/dg11/5ffff7fffff77ff7g20/dg11/7g16/7g36/df",
  "5fdfffffff5ffffcff4ff4ffffecg26/4fffff4fdfff5g11/5fd7g270/effffeffffddg14/effcffffdg25",
  "/efeffcffefdcfffffdg23/7g18/cfffdcffffd5ffffffcfffffffff77ffff6g30/effff77fffff5g10/57",
  "g16/6g15/7feffff7f7fff7f7fffeg17/77g21/eeeeffff77ffff66g28/7g30/7fffffffff777g40/7g145",
  "/eff6f6ffffeg13/efffe6dff7f7dff7ffeg52/6ffffd7g10/dg133/dfdfeg15/5ff7dfdfdfffffd7fffff",
  "fff4ffefffff6g24/dfffeeff4fffff5f66ffffffff5ff7g11/7g27/7f7fff7f7g53/7fffff7g18/6ffff6",
  "g23/4ffffff5ffff7ffffff5ff7f5fffff6fff7g31/4g24/effffeg36/cffffcdffffdffffcfefffffdfff",
  "dg13/dg15/dg22/7f7g18/7ffff7ff77f7ffffff7g49/7fffffff7g25/eg19/7fff7f7fffffffdfffffff7",
  "fffffffffdfeg23/7g25/7g132/7ffdg23/7f77df5fffdfffffff5f77fdffffff7ff77fffffddg20/7f7ff",
  "fff5dg12/"]

/-- Packed bitset 21 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask21 : Nat := sunMask% [
  "g38/dfdg15/6g12/7g22/7g23/5fdg133/eg17/5ffff4g12/6ffffcg18/dfdg15/effffefffff5ffdfdcff",
  "ffffffdfd7g12/eg17/cffffcg12/dg16/effffffffdg15/cg11/efdg11/dg33/5f5g21/5f5g15/dfdfdg4",
  "9/effeff6g22/ddffffdg11/eg48/efffddg65/dg22/dg15/dffffffffdg14/dg41/dg26/dffffffffdg54",
  "/6g30/dg328/7ff7g17/5g11/dg11/dg11/7ff7g98/7g43/6g11/7g11/7g273/effffeg20/effeg30/efff",
  "feg54/cffffcffffddffffffcg10/7g35/eg11/5g10/dg46/7f7g44/effefffff7fffff6g59/7g11/7g186",
  "/eff7g20/effff6ffffffdff7ffeg52/6g16/dg159/dfdffffff7ffffffff5ffefffff6g24/dffffefffff",
  "fffdff6ffffffff5g14/7g33/7g55/7fffff7g18/eg28/4ffffff5ffff7ffffff5ffff5fffff6g35/4g24/",
  "eg41/cffffcdffffdg12/dfffdg29/dg145/eg19/7g13/dfffffff7g11/eg49/7g132/7g30/df5fffdffff",
  "fff5f7ffdffffff7ff7g28/7fffffffddg12/"]

/-- Packed bitset 22 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask22 : Nat := sunMask% [
  "ffffffeg31/dfdfffffdfefffff7fffffffffdf6ff77g22/76fffeg19/5g133/efffeg13/5fdfe4fffff7f",
  "fffff6ffffcg12/7fffffdfdffdg17/effffffefdfccffffffffdff7g12/efffeg13/cffffcg29/effffff",
  "ffdg19/efffffffefdg11/dg33/5fdff75fdg15/5fdg15/dfdg56/e7g23/dg14/eg84/7g36/dg10/dfffff",
  "7fdfffdg15/d7g12/5fffffffffdfdg37/dfdfffdg31/dffdg23/7g17/7fffffffff6ffffffeg23/dg247/",
  "7g17/7g51/7g31/dg11/dg11/dg35/dg77/7g16/eg324/effffeffffddg22/dg27/effcg11/dg42/cfffdc",
  "fffff5ffffffcfffffffff7g36/eg11/5g10/5g17/6g17/effffff7fff7f7g21/77g21/effeffff77ffff6",
  "6g263/effffeg13/efffeeffffffdfffffeg52/eg16/dg157/dfdffffffff7ffffffffdffffffff6g24/df",
  "ffffffefffffdff6ffffffffdg14/7g29/7fff7f7g53/7fffff7g18/effff6g23/4ffffff5ffff7ffffff5",
  "g10/6g35/6g24/effffeg36/cffffcdffffdffffdfefffffdfffdg13/dg15/dg48/7fffff7g64/7g25/eg2",
  "3/7fffffffffdfffffff7fffffffffdfeg23/7g158/7g26/7fffdf5fffdfffffff5ffffdffffff7ff7g30/",
  "7fffff5dg12/"]

/-- Packed bitset 23 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask23 : Nat := sunMask% [
  "g38/dg30/77g21/ef7g157/eg17/dffff4fffff7g11/cg18/dfdg15/eg10/7fffffeg24/eg17/cffffcg12",
  "/dg16/eg24/eg59/dfdg21/dfdg13/7fdfdg57/6g23/dg11/effffeg82/7g22/7g30/7g21/df7g11/7g51/",
  "dg35/dg26/7g27/6g296/7ff7g59/7ff7g17/dg11/dg11/dg11/7ff7g20/dg77/7ffffeg11/eg32/eg291/",
  "effffeg54/eg59/cffffcfffff5ffffffcfffffffff7g48/5g28/7g22/7f7fff7f7g44/effffffff7fffff",
  "6g59/7g10/77g210/effffeffffffdfffffeg52/eg170/dff7ffdffffffff7ffffffffdffffffff6g38/df",
  "76g23/7g27/7f7fff7g55/7g24/effffeg23/4ffffff5ffff7ffffff5g10/6g35/6g24/eg41/cffffcdfff",
  "fdg12/dg179/eg41/7g11/eg182/7g26/7ff7ff5g11/5ffffdffffff7ff77g35/7dg12/"]

/-- Packed bitset 24 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask24 : Nat := sunMask% [
  "fffffffff7g28/dg25/effff77g23/6g157/eg17/dfdfe4fffff7g11/cg12/7fffffdfdg20/effffffefdf",
  "ecffffffffdg15/cfdfeg13/cffffcg58/efffffffeg13/dg33/dfdff7dfdg15/dfd7g12/7fdfdg56/e4g2",
  "3/dg11/effffeg48/eg29/dfdf7g22/7ffdff7fffffffdffdff7fffffffff77fdg19/df7g11/7fffffffff",
  "dg15/cfdg21/dfdfffdg23/efffffdfdg26/7g27/6g278/7g17/7ff7g62/5g17/dg11/dg11/5ffff7fffff",
  "f7ff7g98/7ffffefffff7ffffeg325/effffeg56/effeg54/cffffcfffff5ffffffcg15/eg30/eg11/5g28",
  "/6g17/effff7f7fff7f7fffeg40/effefffff7fffff6g263/eg18/effffeffffffdfffffeg203/dfffeg15",
  "/dff7dfdffffffff7ffffffffdg37/efffffffffdff6ffffffffdg14/7g27/7f7fff7g55/7g24/6ffff6g2",
  "3/4ffffff5ffff7ffffff5g10/7g35/6g24/eg41/cffffcg10/efefffffdg86/7f7ffffff7g83/eg53/eg1",
  "82/7g26/7ff7ff5g11/5ff7fdffffff7ff7g36/7dg12/"]

/-- Packed bitset 25 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask25 : Nat := sunMask% [
  "7ff75f6ff76g17/5fffffffefdfff6ff7cf6g11/6fffcf6ff77fffffffffefcg10/74fffeg13/6fffff5g1",
  "23/dff7ffffffefffeeffffffffefc75fcfe4efffe7g11/cffffff6fffe77fffffdfdffd6fefe7g11/cfff",
  "fffefdfc4dfdff7fffff7g12/cfdfcdffffffefffcecfffcccfdfecg18/eg16/dffdffdg10/efffffffffd",
  "fdfcfdfcfdfdfdg29/7f5fd7775fdfff7g11/dfdfff7ff7f7ffff7fdfdfff7ff7f7g26/d7ffffdf77dfffd",
  "f6ff6ee4ffff6g10/4efff64ecff6f6ffffff4ffeffffffffeffecfeffe7fdfffdffff6g20/efffcffff66",
  "7dfff5f5fd75dffffff4fdf74ffffffefff76fffffffff7ff5ff6fffffefcdfdffd6ff7d57ff67fdfffdfe",
  "feedfffffffffc6fcffff77ffff5fffffdfdfdf5dffdffdffffffdfdffdg18/dfdfffdffff7ffffffffdff",
  "dg12/dfdffdffdff5g17/7g17/5ffffdf7ff6ef4fff4fffffffeffffffff6ff5ffecf6ff6ef5g11/6ff6eg",
  "13/effedg25/cff64fdfff5g121/7fff7fffff7g37/7g17/7ff7ffffffff7g14/77g17/7fffff7fffffff7",
  "fff775fffd7g10/5f5fff77ffffffdg11/dfffff7ffff77fffffdfffff7fff77g10/dfffff77g10/dfdfff",
  "57ffd7f5g10/54g18/dfd6efffffff5feffcffdffdfff6edg12/7fd745ffffffffd6ffffff7fffdff4ffff",
  "ffdfdf55g244/ddeffefecfffdcffffffeffffeefeffecffeddg22/dg27/effcffeffefffffddfffdfffff",
  "ffdfff77ffffeeg16/57cfff5cfffff6effffecg15/eg13/efff6g12/cg10/57efff47ffff55g14/df6cg1",
  "0/76dfcf6fdff7e4dff6e4ffeefcg15/77fdfdfffffcf65g16/76ffdf64g146/dfdg11/dffff7fffff7dg2",
  "8/7ffffdfdfffdg11/dfdfffffffffdfdg253/dfdff7ffffffcfffceg10/cfdfdf77dfdfd7ffffc6ffffff",
  "ffdfffefffffffff7fffffffffcf67g10/cfffefffffdff6ffffffffdff7fffffdeff666ffff55ffffffef",
  "ff5feff647fffffffff6c4fffefcfffffdffffffeffeffffffffeff66g10/64cffff77ffffffeff647ffff",
  "f55ffff56ffff6ffdff6ffffffeffff7ffdff4ffffff5ffff5fffffcdfdffffffff7g12/7fdff5g17/7ffd",
  "ffdcfdff7ffdfffffdfddefffeedg13/efefffffffeffeeeffffffcfeffcdffffdfffecfefffffdfffdfef",
  "ceedfffffffffecfffffffefffccg15/77ffffe6fffffefffffffefff6ffff667fff6e7fffef76ffefffff",
  "fff6ff7e7g12/6ff67g17/776fff6ffffeffffffff5fff5d6fffffefffdcg10/5effff5c5fffdd5fffddg1",
  "1/dffffffefffffdffffdffff7g11/5effff7fffffffcfffdg136/7g26/7ff7df5fffddffffffdffffdfff",
  "fff7ff7ffffffdd7ff75g17/7fffff5dffffdfffffff"]

/-- Packed bitset 26 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask26 : Nat := sunMask% [
  "ffffff7ff77g27/dfff7ff7dfeg15/cf6ff77g22/76g23/7g133/efffeeg12/dfcfe4fffff7g11/cg12/7f",
  "ffffdffffdg17/cffffffefdfc4g11/7g12/efffeg13/cffffcg41/dg16/efffffffffdfdfffffffffdg33",
  "/dfdff75fdg15/dfdffffffff7ffff7fdg45/77g11/e7ffff6g18/dg14/eg17/effdg63/77g35/ddfdffff",
  "fffd5fff77fdfffdg15/d7ffffff77ffff5fffffffffdg39/dfdfffdffff7ffffffffdffdg12/dffffdg23",
  "/7g17/7ffffff7ff6ef7fffeg19/5fffdf7ff7ff5g15/eg185/7g37/7g17/7g51/7g31/dg11/dg11/dg103",
  "/d7g13/dg10/edg27/6g10/dg11/dff7g246/efffffeffffeg12/effffedfffddg22/dg27/effcfffffeff",
  "fffdg42/cfffdcfffff7ffffffcg15/eg30/eg10/77g10/77g16/6eg14/efeffff7f7fff7f7g21/77g29/7",
  "7ffff66g171/7dg35/dg15/dg11/dfdg265/effffeg18/dfdffffffff7ffffffffdg50/6ffffffffdff7g1",
  "1/7fffff7g12/effff7fffffffff7f7fffffcfffffdg33/7fefffff7g24/6ffff6g23/4ffffff5ffff7fff",
  "fffdg10/7g35/7g24/efffeeg36/cffffcdffffdffffcfefffffdfffdg16/effffffffefffcg23/7g24/7f",
  "ffff7fffff7g17/7g60/efffffeffffeg16/ddg10/dg12/dffffffeg27/7fffff7g148/7g29/7df5fffdff",
  "fffffdffffdffffff7ff7g30/7fffff5dg12/"]

/-- Packed bitset 27 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask27 : Nat := sunMask% [
  "ffffff7g35/7ff7g20/7ff7g10/eg12/7g148/dff7ffffffefffeg15/dfecg17/dffffff7ffff77fffffdf",
  "ffff6fffe7g11/cffffffefdfc4dffff7g20/dfdg11/dffffffcfffffeg38/dg23/dfdg41/7fffffffdg17",
  "/dfdg13/7fdffffffff7f7g34/7fffffffefffee6ffff6g10/eefffeeeeffff6g18/effeefeffe7g10/eg2",
  "0/efffefffff67ffff7fdfffddffffffdfdffdffffffeg17/dg11/dfdfffffffddfffeffdfffdfefeedfff",
  "ffffffceg12/dfffffdfffffffffdffdg30/dfffffdg13/dffdg12/dg10/5g42/7fffef4fff4fffffffeg1",
  "1/5fffcf7ff7ffdg11/6ff7eg13/efffdg31/dfff7g121/7fff7fffff7g55/7g11/7g15/7g17/7fffff7g1",
  "1/775fffd7g10/5g13/dg17/7ffff77fffffdg21/dg17/dfffff77ffd7fdg10/dg23/eg12/dfffffffff6e",
  "dg14/d7c5fffffffff6g10/dg14/5g245/deffffecfffdeffffffeffffeffffffcfffddg22/dg27/effcg1",
  "1/dg12/dg33/dcfffffeg22/eg17/eg23/dfffffcffffffdg14/dfecg11/effcfefdfffecdffffdfffffdg",
  "18/dfffffffcfeg23/ecg146/dfdg11/dg11/dg28/7ffffffdfffdg11/dfdfffffffffdfdg253/dfdff7ff",
  "ffffcffffeg18/dffff7fffff7ffffffffdfffeg19/cg26/6g11/7fffffdefff66ffff55ffffffefffdfef",
  "fecg10/7d5fffffdfffffdfffffffffeffffffffeff66g10/66eg12/efff67ffffff5ffffd6ffff6ffdffe",
  "g11/7ffdffcffffff5ffff5ffffffdfdffffffff7g38/dffdcfdg15/efffefdg13/efeg11/efffffffdfff",
  "fddffffffffecfefffffdfffdfffceedg18/efffccg22/7g17/7g12/7g18/7ffff7g12/7fff7g19/7g29/e",
  "fffdcg10/5effffdd5fffddffffddg11/dffffffeg27/5g13/cg171/df5fffddg18/7ff7ffffffdffff75g",
  "23/5dffffdfffffff"]

/-- Packed bitset 28 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask28 : Nat := sunMask% [
  "ffff7g59/efffff7g23/6g147/dff7ffffffeffffeg12/dfcfe4fffff7g11/cg10/e77fffffdfdffdg17/c",
  "ffffffefdfe4g24/cfdfedg12/cffffcdg40/dg16/efffffffffdfffffffffdg35/dfdff7dg17/dfdg13/7",
  "fdfdg45/dg10/e4ffff6g18/dg11/eg53/eg17/dffffdffffffcfdf75g24/dffffffffefdffdffdfffff5f",
  "fff7fdg19/ceg12/7fffffffdfffffffdffdg30/dfffffdg13/dffdg12/dfdg51/7fffff7fffeg19/7ffff",
  "f7fffff7g15/eg175/7g47/7g17/7g65/5g17/dg11/dg11/dg10/7g56/dff5g30/dg11/5ffffdffdffdfff",
  "ffdg26/dg11/dg260/deffffeg18/effffedffffdg50/effcg11/dg12/dfff77g24/dffffcfffff7ffffff",
  "dg15/eg41/77g28/eeg14/efeg16/eg54/eeg146/dg77/dg11/dg255/dffff7ffffffcfffeeg12/dfdff7d",
  "g10/7ffffffffdg37/efffffffffdff6g17/dfffff7fffff5g29/7fffffdfffffdg60/5ffff56ffff6g23/",
  "4ffffff5ffff7ffffffdg10/7g60/efffffdg35/cffffcg10/efefffffdg51/7g36/7ffffff7g16/7g54/7",
  "fff7d6fffffeffffcg17/dg23/dffffffeg10/dg16/7eg180/7fffff5g11/dffffdffffff7g10/dg28/7dg",
  "12/"]

/-- Packed bitset 29 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask29 : Nat := sunMask% [
  "g94/eg147/dff7g10/eg15/dfe4g17/cg10/e7g29/cg10/e4fffff7g20/dg20/cfffffeg38/dg170/effff",
  "f6g16/6efffffeg22/eg41/efffff7fffffffffdffdffffffffdffdg38/dffdg32/ceg28/dffdffffffffd",
  "g41/dffdg23/5g280/7g89/7g17/7g17/77fffff7g47/7g56/dffdg11/5g35/dg11/dg14/dff5g20/dff5g",
  "261/efeg20/effefffffdg50/effcg11/dg16/7fffffeeg22/7cfffff6g22/eg17/7g12/dg10/77ffff7g2",
  "3/eeg14/efefffffeeg64/eeg146/dg65/dg11/dg11/dg260/7g11/eg17/7fffff7fffff7g59/6g17/dfff",
  "f77ffff75g29/5fffffdfffffdg22/7g11/7dg16/77g11/5fffff6fffffeg17/cg11/5g17/7g17/5g38/df",
  "fdffffeg29/efffffffffeffcfffffffffeeg15/dffdg23/cg16/7g29/6fffffe7g22/e7g71/cg16/7cg11",
  "/dg11/dg22/7g11/7g251/7dg12/"]

/-- Packed bitset 30 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask30 : Nat := sunMask% [
  "1bd3f92ffff88adffa0ac3fc1fdff93bd3f92ae7fa0ff3ff8adff8ffffffcacff80bc3f85bf3f90acbf9ff",
  "fffffac3fa4ac7fa2acffd8ac3f89bfbfd139f1102ff1106ff00028f824fcf44339f118acfa802ff61aaaf",
  "ff33dff3eaffaa9f8f9813bf3112af05fffffff2cf08539ff3228f00828ff09bff9dff9bbd13ff3502da0f",
  "2fb3b60fde04f39315ffffff2ff2458a9efeffffffca9acc0392f413b315229205fffffff3d24cffffffaf",
  "9f0493f3159bfb9dfffffffeff46fede00ff8280ff9f91fb9311fac620ffffffff8ef8ffbb33fa8a8afb83",
  "0ffbff91fa821ffffffffaeaaffbf313ffff55fa8200fbfb9fffffff02fff002da8ffaa2805fdf55ffffff",
  "0fce0402f205cecefcd79bffca8a9803964013bf11028281ffffffffef0ffffffff2ff068ff210fbfb9d33",
  "b73323ffa266fee6ffffffafaeaa73b33726e622fafbfbeaaefaffffffeaaaaa63a23f37b33732a2a3ffff",
  "fff2ff2a62a23222bf22e2a222bbfbbf13931102ff104ada3022f290ffbe3a3393155bd71502f211ffffff",
  "5fdf77fa8a981b82309bbf9902821ffffffff6c6fcf393132fff108aaf98dbfb9d13931113ff119bdb9913",
  "93b11f9f1133931313d7111fff139b9ffd539b71dfdfdd1f931113b73117b311fffffff3f33b539333739f",
  "11d3931bffffff1397510affc1ffffff2286f00ffec073b7ff0ace4f23f67b9b9ff9139f71eaeeea038e4f",
  "13b751ca9ecdg12/42865f238ffa828640dbffdd13931122ff88fefa88028fa80ffe8077f7fd02c60002f2",
  "c1cecffc33fb73cefa9a03820017b3f102820ffffffff2c20952863222cf00928a00fbfbbf3fb33b1fff00",
  "1fff001f82f01f8e047fdf551fc700fff2f99f8ef81f9bf1df8a8c1f82f01fb3113fa2g10/c2085faf123f",
  "8f809f8a0fdfffdd13bf1513ff1553df159bffddg18/93fb159b9fffffffffdb9bdd17bb1513bf1557df55",
  "fffffff3df1d53bb1733bf3f939b159bfb9d1f939903ff814bda904b8280g12/0fc6e023f2818b8ff8ffff",
  "ffdb8a880382f333b3b30792c1fffffff3f2f843f6f2238f81838288dfffddg120/9b9bbf13fff142da20a",
  "aaaae1f8e2033933102e62ff2f2219b9ff9139f31efceec139331ffffff46cf65fffffffacaa862a632228",
  "f20f28f209bfbbffff775aaff22ceff468ffe888fae00fff7558aee00ffffffaaaefadffffdcaaf8f8ba60",
  "0bbf7518aaf03fffffffaeff8fbf713eeef44ffffffbbffbf53971113ff00ffdb91028a801f9f313393110",
  "2c6f202ff01aaaefa5f9b35caca888b8a883fb333028a23fffffff2ea2af28f12f29f038f8308fbfb9ddfd",
  "fdddaff888ada88cecece8fcf88ffdfddcaff88cefeed8acef89bdbb9ffffff8bcb899bfbd99acb89fffff",
  "ffaca88caea9aaecf8f8efa8fffffff9b9bd9caff98dbdbd98a8a988f8e98bbbbfbaaeebacefefd9bfff99",
  "b9bb9ffffff8b8fb89bbb9faaaabbfffffffacef9cacb9ffaff988a8a9c9bfbfdf79fd1fbff91f2de80f2b",
  "6a2ff9ec1f3f791f3d791f2ff81fafefff39ff1fa9e88f396a0f3b791f296f1fffffff2d688f296f2ff9f8",
  "2f29680ffffbg121/13ff9313ff9f0fdf828282a28f8e823b979362e6a202f28f8f8efa939bb3ceeefe8b8",
  "a8a13f39g14/2c28a539393229f8af2838ffffbdf9393f1f2ffffc6def4c282f08f8ef0bb9ff397d7f18af",
  "2f3ffffff939bf1ca8bffa382f0b3b3f18682f9fffffff2c7ffe6d6ffffffff8282f49bfbfddbff9942ff0",
  "002fe008afe884ffe0033f711ffffff02f6019bfff957ff75cafe88f3f604ffffff0af663fffffff2f6085",
  "3f713ffffffc6f644ffffff57df5d4fff4447de44c7c6d54fce457fd75547c64447f645ffeefe57df7fffc",
  "ecc47c6447ff7f747d645ffffffffce4c47c75767cf44c7cec4ffffff33db1902ff0802daff028affff8e0",
  "83b9f1902cf0817ff19cfcefc139b3bca8acf0f8a2813ff19038a09fffffff2ca0f538a1a66cf4cf28a0d9",
  "bffff93ff1313ff1173ff33139f991f9f11b39f1113df1113ff11bbfffbffffffdb9f991b9f1913bff1139",
  "f59g12/53ff13339f119f9f91dfffdd9f9b99f2ff808ade8c128a80ff8ef8fb9f5113d711g12/139bf1fff",
  "fff9b8af853b33102c201fffffff2c3094f8212ffffff8afa889ffb9d13d313ffffff46de470fca810fce1",
  "133d3110fc701ffffff8acef913df71caca8f07ce0113f31302f201fffffff2c20942c61366cf45ffffff9",
  "bfb9dffffff13ff51ffffff939391g13/bd75f13f311bb9ffbffffffdf9b9933b3b313b311139311ffffff",
  "f3df1d5bd313339f11f393119bfb9d"]

/-- Packed bitset 31 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask31 : Nat := sunMask% [
  "1bd3f90ffff80adbf80ac3f81fdff93bd3f92ae7fa0ff3ff8acff8ffffffcacbf80bc3f81bf3f90ac3f9ff",
  "fffffac3f84ac3fa2acff88ac3f89bfbfd139f1102ff0002df00028f804fcf44339f118acf8802ff01aaaf",
  "ff139ff1eaffaa8b8f8813bf11028f01fffffff2cf08539ff3228f00828ff09bff9d9b9b9d13ff1502da0f",
  "2fb2a60f9e04339315ffffff0ff2058a9efcffffffca9a8c0392f413b315029205fffffff2d20cffffff2f",
  "9f0493f3159bfb9dfffffffeff44fada00ff8280ff9f11fb9311fac600ffffffff8ef8fbbb33fa8a88fb82",
  "0ffbbf11fa820ffffffffaeaaffbf313ffdf55fa8200fbfb9dffffff02fff002da0ff282805fdf55ffffff",
  "0fc60002f201cecefc139bffca8a8803820013bf11028201ffffffffcf0ffffffff2ff008ff200fbfb9d33",
  "b33322ff2266fe66ffffffafaeaa33b33322e622fafafbaaaefaffffffeaaaaa23a22f33b33322a223ffff",
  "fff2ef2a62a23222af22a2a222bbfbbf13931102ff1002da1002f290ffae3233931113d71102f211ffffff",
  "57df75fa8a980382109bbb9902821ffffffff6c6fcf393132fff108a8f989bfb9d13931113ff119bdb9913",
  "93911f9f1133931113d7111fff119b9ff9139b31dfdfdd1f931113b311139311fffffff3f33b539313339f",
  "11939311ffffff13975102ff40ffffff0286f00ffe4033b77f02c64f22f6639b9ff9139f71eaaeea03864f",
  "13b7518a8ec9g12/42865f228ff08286409bffdd13931102ff00fada88028f800ffe0077d7f502c60002f2",
  "01cecefc33bb33cafa8803820013b3f102820ffffffff2c208428212228f00828200bbfbbf3fb3331fff00",
  "1fdf001f82f01f8e007fd7551fc600fff2f19f8ef81f9bf1df8a881f82f01fb3113fa2g10/c2085f8f123f",
  "8f009f820fdfffdd139b1513ff1513db159bfb9dg18/13fb159b9ffdffffffdb9b9d139b1513bb1557df55",
  "fffffff3db1d539b1733bf37939b159bfb9d1f939103ff8003da80038280g12/0fc68003f2818b8ef8ffff",
  "ffcb8a880382f033b3b3038281fffffff3f2f843f2f2238f80838280dfffddg120/9b9bbf13fff102da20a",
  "aaaaa0f8e2033933102c62ff2f2219b9ff9139b31ceceec139331ffffff46cf65fffffffacaa862a232228",
  "f20f28f209bfbbddff755aaff22cefe448ff6808fae00fff7558ae600ffffffaaaefadffffdcaae8f8ba60",
  "09bb7118aaf01fffffffae6f8dbb713eeef44ffffffbbffbf13931102ff00ffdb110282801f9f113393110",
  "2c6f002ff01aaaefa1f9b31ca8a888b8a883fb333028201fffffff2e22af28f12f28f008f8200fbfb9ddfd",
  "fdd8aff888ada88cececc8fce88ffdfdd8afe88cefecd8acef89bdbb9ffffff8bca889bfb998aca89fffff",
  "ffaca88caca9aaacf8f8afa8fffffff9b9b998aff989bdb998a8a988f8e98bbbbbbaaeebacefedd9bfff99",
  "b9bb9ffffff8b8f989bbb9faaaabbfffffffacaf8ca8a9ffaff988a8a989bfbfdf39791f3ff91f2de80f2b",
  "6a2ff9e80f3f791f3d791f2ff81fafefff39fb1fa9e88f39680f3b791f296f1fffffff2d688f296f2ff9f8",
  "0f29680fbffbg121/13ff9313ff9f0fdf820282820f8e8233939322e6a202f28f8f8efa139bb3cecefe8b8",
  "a8a13b39g14/2c28a539393228f82f2828ffbfb9f9393f1f2ffffc6def48282f08f8ef0b39ff193d7f182f",
  "2f1ffffff939bf1ca8aff8382f093b3f18282f1fffffff2c2ffc6c6ffffffff8282f09bfbfd9bff9902ff0",
  "002fe008afe880ffe0033f711ffffff02f6019bfff957ff75cafe88f3f600ffffff02f601fffffff2f6085",
  "3f713ffffffc6f644ffffff57d75547ff4447de4447c6c44fce4477d75547c64447f645efeefe57df7fffc",
  "ecc47c64477f77747c645fffffff7c64c47c65667cf44c7c644ffffff139b1902ff0802daff028affff8e0",
  "8339b1902ce0813fb19cecefc139b39ca8a8f0f8a0813bb19028a09fffffff2ca0f428a1a66cf4cf28a089",
  "bfbfd13ff1113ff1133ff33139f911f9f11339f1113df1113ff11bbbffbffffffdb9f99139f1113bff1139",
  "f11g12/53ff13339f11939f11dfffdd9b9b99f2ff008ada88028280ff8ef0f39f1113d711g12/139bf1fff",
  "fff8b8af813b311028201fffffff2c2084f8212ffffff8afa889bfb9d13d311ffffff46de450fc2810fce0",
  "133d3110fc601ffffff8acef913db31caca8f03c20113f31102f201fffffff2c20942c21366cf45ffffff9",
  "bfb9dffffff13ff11ffffff139391g13/3d71f13f3119b9ff9ffffffdb9b9933b33313b311139311ffffff",
  "f3df19539313339f11f393119bfb9d"]

/-- Packed bitset 32 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask32 : Nat := sunMask% [
  "ffffffafffffbbdfffaeefffbfffffbfdbffeeefffafffffbbg10/eadfffbbfbfffffbffabebfffffffffe",
  "fbffffffffbfdffffaefffffffff9f9f95dbff1fdfff55ffffffcfef46bfdf99dfffffc6ff71bbffffffdf",
  "ffeaffaabfafbab3bf31feef55fffffffecf0fffffffa28f2f93dfff9bffbdfffffdffffffdfffdf6ffff7",
  "cfff44fffffdffffff6ffff5dg11/cfffec67fff657ff5fefff45g11/cffffffefff6cd7fff5g13/effc6f",
  "fdf55ffbfa2ffbf99ff9fd9fedf64g11/9ffbf3bfeffbaffbf2ffbfff1fa9g10/effag11/7fffdff7fbg28",
  "/5fff55ffffff4fcf44f6ff15ffffffd79bffcedfdcf3b762ffffffaab3a3ffffffffef4ffffffff2ff2f9",
  "ffffffbffbdb7bff3e7ffe2fffff7ffffffafaffaffbfff66e6f6fffffffbg10/efbeeae3a67f37bf77baa",
  "6f3fffffff6fffaffffff22bf6ae3eff3bbffff7ff7ffe6ff76ffff7767f6f6ffff7g10/77766f6f7fffff",
  "f7ffffffefefe7ff777ffffffeeeefffffffff6e6feffffff6fff7feeefffffffff17d35f93ff5fdfdfdfb",
  "7f7ff1fff5fbfdbdf57f75f1fff5f9fffff73db7fdfdfdf7ff77f13ff7fbff35ffffffff7f77fffffff73d",
  "f7fd3g10/9fbff98effc1g12/0ffec5ffbffffeee4f27f67bdffffd17bf79eefeebafafffffffffeebfddg",
  "24/97fff1dffffdb7b333f3ffabffffffbeafaa3ffea2fffffff7e66e36f6fbffffff33fb7bfefababfa62",
  "3b7b3f3bba32ffffffff6f22bffffff32ef6bb2eff3fbffff7fff7fffff667ffff77ffef6ffff77g10/eef",
  "ffeg20/7feff67fff7g15/ef6effffff7fefeeffeg15/97ff15dffff5g24/97fff5g12/dfdffdb7bf3793b",
  "f15g13/7df1dfffffff3bf3f93ffffbfffbfff9399fffffffbdf95ffa3a3g14/c6e5f7f6f1fbfff9ffffff",
  "ff9aa8ffaaf3f3b3b3ffd6c5fffffffff2f8fffffff38fe9f3fffbfffffdg120/9ffbbf93fff35bff31fee",
  "aae7ffe6fffffff46e66fffffff9bfff91bdf39ffffff33f333ffffffeecf65g18/66cf6effffff9fffbff",
  "ff7fdffffffdfffdfaffeaeefbfeaffffffdeeecdffffffbbg10/dbbf9g10/7ddg13/eeff8ffffffeeefec",
  "fffffffbffbfff9ff99bff99ffdf99aefaba9fffb9ffbb99fecefe8eff99bbfffbdf9bbdfefefeabaababf",
  "bbbfaaaabbfffffffffabag10/bb8fcffdfbffbfdfdffddfffc89bdf99ffffff8fff98ffdfdfcfffcccefe",
  "fd9bfff99bdbbdffffffbbfbbbfbfbd9feffcg20/effag134/79fd9fbff9fffff9ff6f6e6ffbec1ffff9df",
  "7f7d5fefff5ffffffff9ff9fffffff3bea2fffffffa96f1ffffffffdf88ffffffff9faaf3dff1g131/3bbf",
  "fff1fdff3bef2f2dffff7bf9ffbfee6f63efeff9ffffb9b9bfbffffffbbaafa5ff3g15/ee2fag13/aeffff",
  "fffffdfd7f5f2ffffdffffde6aaf2cfeef4ffffffdfd7f58ef6ffffffff939bfbda9bffb3b3f3b3b3f1be9",
  "ff9fffffff6c7g14/8fcff5fbfffdffffb9eaff20bbff31ffffffeffea4bffffbfffffffef6f1g10/7ffbf",
  "fb9fff6f6ffffffaaf66g10/628g12/eefff5ffffff5fdffdcfff64ffdffdffeff76fff67ffdffdffef664",
  "fff75ffffffffdfffffffcdffef66ffffffffdf55ffffffffcffcffffffefcf6ccfcffdffffffffdbddcef",
  "fcag15/ec8ffffffeeefeedfffd9dffffddfdffbcedaffefeaeadfffd9ffcfc9fffffffecacfffffffeedf",
  "ecffffffdfffffbfffbbb3ff737fff333fbfbbffbff3ffffff77ff7737ff73fffffbg12/bbbfbb33bff7fb",
  "bf7bg18/33bffbbffffbg16/dfdfffdd76fefeffeefcffffdd57df5dg12/5fdffdffffffffeefe5ff7fdfe",
  "d6dffffffff6ff5dg12/defffdffffff17ff13ffffff5fdf57afeaafffee11bfdbb94ff765g12/13df79ff",
  "fecfafeeab13f313bff391fffffff6cffbffffff66ef6dffffff9bffbdffffffd3ff5dfffffff7b3bg16/7",
  "5f57ff1dfbg10/dfbb9ff3b3ff73b31dffbb1ffffffff7ff1dffffff73bf3dg12/"]

/-- Packed bitset 33 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask33 : Nat := sunMask% [
  "ffffffafffffbbdfffaeefffbfffffbfdbffeeefffafffffbbg10/eadfffbbfbfffbfbffabebfffffffffe",
  "fbffffffffbfdffffaefffffffff979f1593ff1fdfff55ffffffcfef46bf9f99dfffff86ff71bbffffbfdf",
  "ffeaffaabfafbab3bf31feef55fffffff6cf0fffffffa28f2f93dfff9bffbdfffffdffffffdfffdf6ffff7",
  "4fff44fffffdffffff6ffff5dg11/cfffec67fff657ff5fefff45g11/cffffffefff6cd7fff5g13/eff46f",
  "fdf55ffbfa2ffbf99ff9f99fedf64g11/9ffbf3bfaffbaffbf2ffbfff1fa9g10/effag11/7fffdff7fbffb",
  "g25/5fff55ffffff4fcf44f6ff15ffffffd79bffcedfdcf3b762ffffffaab3a3ffffffffef4ffffffff2ff",
  "2f9ffffffbffbd37bf73a3ffe27ffff7ffffffafaffaffbfff66e6f6fffffffbg10/efbeea63a67f37bf77",
  "baa6f3fffffff6fffaffffff22bf6ae3eff3bbffff7ff77fe6ff76ffff7767f6f6ffff7g10/77766f6f7ff",
  "ffff7ffffffefefe7ff777ffffffeeeefffffffff6e6feffffff6fff7feeefffffffff17d35f93ff5fdfdf",
  "df37f3ff1fff5fbfdbdf57f75f1fff5f9fffff73db7fdfdfdf7ff77f13ff7fbff35ffffffff7f37fffffff",
  "73df7fd3g10/9fbff98effc1g12/0ffec5ffbffffeee4f27f67bdffffd17bf79eefeebafafffffffffeebf",
  "ddg24/97fff1dffffd37b333f3ffabffffffbeafaa3ffea2ffffff77e66636f6f3ffffff33fb7bfefaba3f",
  "a22337b3f3bba32ffffffff6f22bffffff32ef2bb2eff3fbffbf7fff7fffff667fff777ffef6ffff77g10/",
  "eefffeg20/7feff67fff7g15/ef6effffff7fefeeffeg15/93ff15dffff5g24/97fff5g12/dfdffdb7bf37",
  "93bf15g13/7df1dffffffb3bf3f93fff7bbffbfff9399fffffffbdf95ffa3a3g14/c6e5f7f6b1fbfff9fff",
  "fffff9aa8ffa2f3f3b3b3ffd6c5fffffff7f2f8fffffff38fa9f3fffbfffffdg120/9ffbbf93fff35bff31",
  "feeaae7ffe6fffffff46e66fffffff9bfff913df39ffffff33f333ffffffeecf65g18/66cf6effffff9fff",
  "bffff7fdffffffdfffdfaffeaeafbfaaffffffdeeecdffffffbbg10/dbbf9g10/7ddg13/eeff8ffffffeee",
  "fecffffffbbffbfff9fb99bff99ffdf99aefaba9fffb9ffbb99fecefe8eff99bbfffbdf9bbdfefefeabaab",
  "abfbbbfaaaabbfffffffffabag10/bb8fcffdfbffbfdfdffddfff889bdf99ffffff8fff98ffdfdfcfffccc",
  "efefd9bfff99bdbbdffffffbbfbbbfbfbd9feffcg20/effag134/79fd1fbff9fffff9ff6f6e6ffbec1ffff",
  "9df7f7d5f6fff5ffffffff9ff9fffffff3b6a2fffffffa96f1ffffffffdf88ffffffff9faaf3dff1g131/3",
  "bbffff1fdff3bef2f2dffff7bf9ffbfee6f63ef6ff9ffffb9b9bfbffffffbbaafa1bf3g15/ee2fag13/aef",
  "ffffffffd7d7f5f2ffffdffffde6a2f2cfeef4ffffffd7d7f58ef6ffffffff939bfbda9bffb3b3f3b3b3f1",
  "be9ff9fffffff6c7g14/8fcff5fbfffdffffb9eaff20bbff31ffffffeffe24bfffbbfffffffef6f1g10/7f",
  "fbffb9fbf6f6ffffffaaf66g10/628g12/eefff5ffffff5fdffdcfff64ffdff5ffeff76fff67ffdffdffef",
  "664fff75ffffffffdf7fffffcdffef66ffffffffdf55ffffffffcffcffffff6fcf6ccfcff5ffffffffdbdd",
  "ceffcag15/ec8ffffffeeefeedfffd9dffffddfdbfbcedaffefeaeadfffd9ffcfc9fffffffecacfffffffe",
  "edfecffffffdfffffbfffbbb3ff337fff333fbfbbffbff3ffffff77ff7737ff33bbfffbg12/bbbfbb33bff",
  "7fbbf7bg18/33bffbbffffbg16/dfdfffdd76fefeffeefcffffdd57d75dg12/57dffdffffffffeefe57f7f",
  "dfed65ffffffff6ff5dg12/defffdffffff17ff13ffffff5fdf57afeaafffee11bfdbb94ff765g12/13df7",
  "9fffecfafeeab13f313bbf311fffffff6cffbffffff66ef6dffffff9bffbdffffffd3ff5dfffffff7b3bg1",
  "6/75f57f71dfbg10/dfbb9f73b3bf73b31dffb31ffffffff7ff1dffffff73bf3dg12/"]

/-- Packed bitset 34 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask34 : Nat := sunMask% [
  "g18/eeeg11/dfffeeeg21/eg43/dg15/dffff5g18/cfeff6ffdffdffffffdffffdffffffffdfffeefffeff",
  "effffffffdfefffdffffffffcfefffffffeedfefffdfffdffffdg18/6ffff7fffff6fffffdg12/dg18/7ff",
  "ffdfffdfffffcdg11/dffffffefff6cd7fff7g16/eg24/dffdffdg11/dg11/effffeffffffdg16/eg15/dg",
  "33/5g11/5fdf77g13/7dfffdffffff7f77g32/7ff7fdg17/efffeeg12/eg11/66fff6g18/effeeef7fe7ff",
  "ffffffefefffffffff7fffeffffff66ff6ee7fff7ffffff7ff7ffeffffeffff7ffff6feg16/77g21/eg17/",
  "eg26/eg11/5ff77ff7ff7g13/5g11/5fff5fdfffdg44/7f77fffffff77ff7fdg11/dfffffeeffe7g12/4ff",
  "ef7g10/5fffffffdffffdg25/effddg24/d7fff5dffffdfffffff7ffeffffffffeefeefffef6fffffff7ff",
  "7g14/7ff7ffefefeg25/7f67ffffffff6fffff6eff7ffffff7fff7fffffef7fffff7g49/eg23/efeg15/eg",
  "69/dg11/dg35/dg13/d7fdg14/efeg15/cfe5fffffdfffffdfffffffffefdffeeg11/ecdfffffffff6g10/",
  "dfeg12/dg120/dffffff7fff77ffffffeeefe7ffeffffffff4eefffffffffdffffdg25/efffdg18/66dffe",
  "ffffffdg29/effffeg30/dfffdg11/ddg14/effcffffffeeffecg14/dffdg15/efeg11/dfecffedffffdff",
  "ffffffdffdfefefeg13/eg13/efeg14/efffffffffdfdffdg18/cffffeffdfffcfffecffffffdffffdffdf",
  "fdg17/dg25/effeg134/7dfddg13/6f6e7fffef7fffffdf7ffd5g14/dffdfffffff7feeffffffffefefdff",
  "ffffffdfcdffffffffdfeff7g135/7ffffff7ffffffef6f6dfffffffdffffefff6ffffffdg23/dg20/7feg",
  "13/eeg16/6g11/6efffcfeff6ffffffdfdff5dg12/7dffffefffff7g11/efffdfffffff7g27/dffffffeef",
  "ff7g12/eg22/dg21/6fffffffffefeg11/efdg12/eefff5ffffff5fdffdefff66ffffffffeff76g10/dffe",
  "f67dffffdffffffffdfffffffcdffef6g11/ddffffffffcffcffffffefdffccfcg16/effeeg15/efefffff",
  "ffeeffeffffffdffffdffdffffefffffffeffdfffddfffffdffffffffcecffffffffeffecg19/7fff77fff",
  "7f7g10/7g10/77g60/77g35/6fefeffeefeffffddf7df5dg14/dg11/eefffffffffefedffffffff7ff5dg1",
  "3/efffdffffff57ff57ffffff7fff7fefffefffffffffdffd4fff75g13/7ff7dg12/dfffdfffffddffffff",
  "f7dfffffffff66ff6g20/7ff7g10/7g18/5g19/dfffdff7f7g12/dffffffff7ff5dfffffff7ff7dg12/"]

/-- Packed bitset 35 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask35 : Nat := sunMask% [
  "g13/bg47/bg17/bg44/bfdg17/dfffdfffff9fdfffffdg33/bfffffdg11/bg11/bfffffffdfffbg24/7dff",
  "f55fffffdg12/dg11/dffffd77fff757ff5fffffddg23/dd7fff5g17/7ffff7fffffb7ffffbdfffffdffff",
  "fdg16/bfffffbfffff3g23/bg11/7g37/5fff55ffffff5fff5dg18/dfffddf3ff7bg31/7ff3fdffffffbff",
  "bdf7fff3fffffbg17/bffffff77g27/bf3ff7f77ff77fbfffbfffffff7g10/73ff7bf7fff7g132/dbff5g1",
  "3/5fff5fffffdf5fff5g31/7bff7g25/7fffffdg35/5fffd5g18/dg10/dg22/ddg24/dffffddffffff7ff7",
  "3f3fffbg11/bfffff3g10/7g14/bfffbfffffbfffffbf7fff7g13/7ff7bfffffff7ff7ff7fffffbffff7ff",
  "f7fffffff7g15/7g37/7fffff7fff7g25/7g23/dffff5g48/dffffdfffff7fffff5g30/dg16/dg16/bbg17",
  "/dfffff9g17/9fffff3f3ffbbffffddg11/bg11/9g11/dg124/bg11/bfffffbg47/bbg11/dg34/bg23/bff",
  "ffffbg30/dbff9g11/dg30/dfffffffbffbffffff9dbfff9g11/bfffffbfffff9ffffffdffff9g11/dffff",
  "fffbfffbg11/bg23/bg256/dg23/dg11/dg26/bffbffffffffbg14/bg11/bg138/7ffffff7g10/7dffff7g",
  "18/dg23/5g54/7g11/7ffffdffffdffffffdffffdg17/bfffffff7fffbf7fff9fffff9g24/dffffdfffffd",
  "ffffbbffffb1fbff3g11/b5fffffbg11/dg23/7fffffffbg14/bbg17/5ffffff7ffffddfff75g11/7g11/d",
  "ffff7fdffffdg16/ddffff7g11/ddg24/dg17/dfffdg17/dg13/dfffdg13/dg11/dfffdg47/bbf3g10/7ff",
  "ffbfffff3ffffff77ff7ffffffbg22/bb73fff7fffffbg18/73fffbg22/dffffffff7g14/ddf7ff5dg35/d",
  "ffffdffffffff7ff7g18/dg18/7fff7fffffbg13/5fff7dg17/9g10/bb77ff33ffff99g18/77ff7dg10/bd",
  "fffffff3ff5ffffffff7ffbg17/5g23/dff3g14/9g20/7ff3dg12/"]

/-- Packed bitset 36 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask36 : Nat := sunMask% [
  "ffffffeg35/eg17/efdg57/dfdfdg19/efefdfffffdfffffffcg17/eg21/dfffffffffcfcfffffffefcfef",
  "ffdfffdg33/46fffffdg12/dg17/6fffffdfffdfffffcdg11/cffffffefff6cdffff5g17/eg16/dffffffd",
  "fffffdg106/7fffffff5ffff7g12/dfdfffdfdffffff77g37/dg17/efffeefffff7ffffffeg11/effef6g1",
  "8/effeefeffe7g10/eg20/6fff6eeffff7g69/eg17/eg10/eefeffffffefffffeg11/5fd77fffff7g17/5f",
  "ffdfdf5ff7dfdfffdfffffffffdfffffffff7fff7fdfffffffffdg10/77fffffff7fdf7fdg17/efffeg13/",
  "eg15/cfefffffdg11/efffeg17/dg31/dffffffff777g23/7fffffffff7g53/77g25/7fff7fffff6f7g53/",
  "7feg23/ef6g36/7fffff7g24/dg17/dg11/dg49/d7fdg11/7g21/6e5fffefdfffffdffffffffdeedffeeg1",
  "1/ecdfffffffff6g10/cfedg11/dg120/dg10/77ffff7g18/dg11/dffffdffdffdg23/dg18/7g11/dfffff",
  "fff7fdg18/effffeffffffdffeddg18/dfffdg11/dg15/effcffffffeffffcg14/dg31/ddfffefeg12/dfd",
  "ffffffeg17/eg11/eg16/efffffffffdfdffdg23/effdfffdfffecdffffddffffdg28/eg23/eg161/cffff",
  "fdffff7dg15/dg12/eg11/eg10/dfcfffffffffdfeg138/7g33/6f7fffeg47/efeg26/dg21/efeffefffff",
  "fdffffdcg13/dfffdfdg20/dg35/dfffffdefff66ffff77ffffffeffff6g15/efdg21/6g11/eeg10/66cg1",
  "2/effff5ffffff5fdffdefff66g12/efffffffdffdffffe6dffffdffffffffdfffffffcfffef7g11/ddg18",
  "/efcffdcfcg15/efffeeg16/eeg10/efffffffdffffddfffffcfdeffefeeffdfffdfffffcdfffffffffecf",
  "ffffffefdfecffffffdg15/77g29/7g60/7g43/effeffffdd5fffddg12/dffffdffffffffeeffdffffffff",
  "edg11/5g13/dffffdg136/7g28/7dfdfffddg12/dfffdffff7g12/dg11/5dg10/7dg12/"]

/-- Packed bitset 37 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask37 : Nat := sunMask% [
  "ffffffefffffffdg17/dbg28/dg18/bg11/bg28/9f9fffff9g13/efefdfffffdg39/bfbfffffdfffffffff",
  "efafffffffff8fafffdfffffffbg19/7ffff7efff45fffffdg11/7g17/d6ffffe7fff5g18/effffffefffe",
  "cfffff5g17/effdfffffbfffffbff9ffdff9g20/bffbfffffbffbg75/7fff77ffffff6fff6ffffff7fffff",
  "fff9bffffdfffffb762g34/eg11/bffffff7efffeafffff7ffffffefaffaffffffeffefeg22/ebefb67f7f",
  "ff7ffff6fbg18/efbfeaefeff7g12/eg56/eg44/efeg19/5fffdfdfffffff7fff5fffdfdf7fffdg15/dfff",
  "ffffff7fff7f7fff7ffff35g10/7g10/dg138/373ffffbbffffffffbffbffffb3fffffffff77ffffffbg15",
  "/bfbfff7f7ffbg18/37bg24/7fff7fffffee7ffff7fffff7g16/eeg24/7fffff7fff7g27/efeeffeg20/5f",
  "ffff5g47/dffff37ffff1g17/bg23/bfff9399ffffffffdff7ffbbf3g15/6effffff1fffff9ffffffff9ae",
  "9ffbafffff7fffff6c5fffffffff2fbffffffff9fe9g11/dg137/9fffbg31/bffdfb9g23/dg60/efbfeag3",
  "2/bf9g10/7dg45/dffbfffff9fffffffffbfbfffffbfffbf9fffefefffffbffffffffdffdfffeg19/bffff",
  "fffffag13/bffcffdffffffffdffdffffe8g28/ecfffffdfffffdffdbfdfffffffffbbbg34/ag137/dffff",
  "f9g10/7ffffffdg10/7dg15/dg13/bg23/bfffffffffdfbfffdg134/3ffffff7ffff3fffbf3fffff7fffff",
  "bfff6ff7g14/bg11/afa7ff7g17/afag14/eg26/dffbffbfffffdfffffffff7fdfff7g10/bbfbffbbfffff",
  "3fbfff7fffffff9fffffffff7g25/dfffff9efffa1ffff31ffffffeffeb5fffffbfffffffff7f5g16/bfff",
  "f6f7fffffffff66g10/eabg24/7fdffdefff64ffdffdfffff7g11/dffff6e7fff75ffffffffdfffffffcff",
  "fffeeg10/55g20/cfedefcg13/ddefffcag16/c8g10/eg12/dfffffbffffffefffefffffdg25/efffecg16",
  "/bbg12/7ffffbffbg13/7f7ffff3g20/bg13/7bg20/bg25/dfffffdd7fffffffeffcffffdd7fff5g18/dff",
  "fffffffeff7ff7fffffedg11/7g18/dg18/7fdf5ffffbffffee1fffffff6fff6g25/effeef7fff3ffffb9g",
  "19/efefeg11/bg11/7g29/5f7fff7g16/b9fffb3ff7ff71fffff5g11/7g11/bdg12/"]

/-- Packed bitset 38 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask38 : Nat := sunMask% [
  "fffff9fffffeffdfffeeebfefffff9ffdbf9fffffffffbfffbg12/dg14/bg13/bfbfbffffffebfffffeeff",
  "cfffbfdffdf9ffeff9fffff9fffffffcfffdfffff9feecfefdg31/bfbfffffcffffffffeefafffffffff8f",
  "afdecfffdfffbffffffff7ff77g11/7cfff47g15/7f5g12/dfdffd67f6f677ff7g17/6fffffffefffecd7f",
  "7d5g16/e6ffdf77ffa2e2ffffb1ff9ff9ffdg17/bbbbfb9bbbffb33g10/37ffffffffafeag32/efffcffdf",
  "bfffffff5fff75ffffffffce6df7fff5ffffffdf9bfffffffff3b66g40/6f6fbffbd77f7f7f3fffafffff7",
  "ffffffeffffaffffff66e67efffffffbg15/b63a6ff77f777fff6f3fffffffaff7effffffebbffae7e6f6f",
  "bg14/7fffffff6ffeffffff7g10/77f7ff7g20/7ff7g11/67g25/efeg16/bff1fffdfdffff7ff5fff9fff9",
  "f9f7fffdg14/b9fffffffff7fbb3f5bbf3ffff3fffffffffbf3bfffffffffdfffdfdfdfffffff7ff77ffef",
  "fcdffffff66e6f75fffc5g15/77fdfffffdffffdffffff67eeef57ff55ffffcdg20/efffdffffddffffff7",
  "f3f1f3ffb9fffffff7bffbffffb1fffffffff7fdfffbfbg15/bfbf3b3f3f7b7f5g13/bf3fbg13/7dffdfbf",
  "bff7ff77fffffee7fff55ffe6f67fff55ffdfffffd74cfff7fddfffffdfdfffffffff7fefff5ff757g26/e",
  "feeffcecfdfffffffbf15fffff5g33/b15g12/dfdfddffbb37ffbf15g26/bfffdffff5fffbffff9399f7ff",
  "f5ffffffffaae3g14/c6eff7ffb1fbg12/9bdff3a2f3f3b7bbfff2c1fffffffff2fbfffffffb8fe9g11/dg",
  "134/dfb9fffbffffffbfffffb9g20/dfb9fffffffffbbbg11/dg33/bbg19/effeeecfff88g30/dbbf9ffff",
  "ffffbffdfffffcbg18/efefeefffffffbg15/8fffffffefafbfffffbfffbf9fefefedffff9ffffffdffffd",
  "fbfbfffbfafag11/bfffffffbfag13/bdffffcfbfbffffdffdffff88g24/eeffecffffffdfffffdbdffdff",
  "ffffebefabfbffd9ffffdbg18/efcfeg17/dfffffdfffdfffffaeg10/bfffffeg17/9fbfffffffffafbfdg",
  "19/eeg12/bfdfcedg11/dffbff9g10/7ffffffdg10/7dffffffffbffffffdffffbdf9ffbffbg20/bffbfff",
  "ffffffdfbffff7dg128/7ffb3ffffbf7ffff3f7bbf3fffff3ffffbb7ee6ef77f3bffffffffbbbbbfffffff",
  "baaaa73f7bg14/af2aag13/6e7effffbg22/b7fbdffff9ffbffbfff7fdfff3ffffffffdfbbf9ffbbfffff3",
  "fbffb7f9fffff9g24/dff7fdfffbfdffffb9ffffa173ff31eefeeb6fff21ffffb9ffffff77f7f5g13/bfff",
  "9f3f6f7fffffffff66g10/eabg12/e6f6f5ffffff7fdf5dffff447fdffdefeef7fffffdffffdd6fee6e5ff",
  "f55ffffffffdfffffffddefeeeeg10/5dffffffffee6effffffffcfefcfcfcg11/1ff6ff1f77g14/1fffbf",
  "9f66ef5f57ff1fdfffffdfbfbfdfbfff6faf3f57ff1g33/efdg11/93f3ff9fffffff77bffbffff93ffffff",
  "77ff5f77fff3g14/dfdf7bbf3ff3bff7ffff5bg19/b9ffbffffd7g16/d9ffffdf77bff3fffff9ffdfd977d",
  "f5dg12/df9bf9ffffffffbbfbf7bff1fffbd9g10/7bg12/dfffddfffbg14/77df57efeaeb4ffff3ffffff6",
  "ff76dffffffdfffffdfdff9ffffffffeeab77ff37fff3d1g18/efefedfffffffffbbdfffffff3ff5ffffff",
  "ff7b3g16/d75f77fb7bfbg13/b9bf3b3fb73b71dffff59g20/9fb9g12/"]

/-- Packed bitset 39 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask39 : Nat := sunMask% [
  "fffbf9fffffafbdffbeeebfefffff9ffdbf9fffffffffbfffbg11/bdg10/bfffbg13/bfbfbffffffebffff",
  "feeffcfffbfdff9f9ffeff9fffff9fffffffcfffdfffff9feecfefdg31/bfbfffffcffffffffeefaffffff",
  "fff8fafdecfffdfffbffffffff7ff77fffffffff7f74fff47g15/7f5g12/dfdffd67f6f677ff7g17/6ffff",
  "fffefffecd7f7d5g16/66ffdf77ffa2e2ffffb1ff9fb9ffdg17/bbbbfb9bbbffb33g10/37ffffffffafaag",
  "32/efffcffdfbfffffff5fff75ffffffffce6df7fff5ffffffdf9bfffffffff3b66g40/6f6fbffbd77f7f7",
  "f3fff27ffff7ffffffeffffaffbfff66e67efffffffbg15/b63a6ff77f777fff6f3fffffffaff7affffffe",
  "bbffae7e6f6fbg14/7fffffff6ff6ffffff7g10/77f7ff7g20/7ff7g11/67g25/efeg16/bff1fffdfdfffb",
  "3ff5fff1fff9b9f7ff75g13/db9fffffffff7fb33f5bbf3ffff3fffffffffbf33fffffffffdfffdfd7dfff",
  "ffff77f77ffeffcdffffff66e6f75fffc5g13/7f77fdfffffdffffdffffff67ee6f57f755ffffcdg20/eff",
  "fdffffddffffff7f3b1f3ffb9fffffff7bffbffffb1ffffffffd7fdfffbfbg15/bfbf3b3b3f7b7f1g13/bf",
  "3bbg13/7dff5fbfbbf7ff77fffffee7fff55ffe6f65fff55ffdfffffd74cfff7fddfffffdfdfffffffff7f",
  "efff5ff757g26/efeedfcecfdfffffffbf15fffff5g33/b15g12/dfdfddffbb37dfbf15g26/bfffdffff5f",
  "ffbbfff9399f7fff5ffffffffa2e3g14/c6eff7ffb1fbg12/9b9ff3a2f3f3b7b3fff2c1fffffffbf2fbfff",
  "ffffb8fa9g11/dg134/dfb9fffbffffffbffffbb9g20/dfb9fffffffffbbbg11/dg33/bbg19/effeeacfff",
  "88g19/bg10/dbbf9ffffffffbffdfffffcbg18/efefeefffffffbg15/8fffffffefafbfffffbfffbf9fefe",
  "fedffff9fbffffdffffdfbfbfbfbfafag11/bfffffffbfafbg11/bdffffcfbfbffffdffdffff88g24/eeff",
  "ecffffffdfffffdbdff9ffffffebefabfbffd9ffffdbg18/efcfeg17/dfffffdfffdfffffaeffffffbfffb",
  "fffffeg15/df9fbfffffffffafbfdg19/eeg12/bfdfcedg11/dffbff9g10/7ffffffdfffffffffd7dfffff",
  "fffbffffffdffffbdf9ffbffbg10/7fffffffffbffbfffffffffdfbffff7dg128/7ffb3fbffbf7fffb3f7b",
  "3f3ffffb3ffffbb76e6ef77f3bffffffffbbbbbfffffffbaaaa73f7bg14/af2aag13/6e7effffbg22/b3fb",
  "dffff9ffbffbfff7fddff3ffffffffdfbbf9ffbbfffff3fbffb7f9fffff9g24/dff7fdfffbfdffffb9ffff",
  "2173ff31eefeeb6fff21ffffb9ffffff77f7f5g13/bffb9f3f6f7fffffffff66g10/eabg12/e6f6f5fffff",
  "f7fdf5dffff447fdff5efeef7dffffdffdfdd6fee6e5fff55ffffffffdfffffffddefeeeeg10/55fffffff",
  "fee6effffffffcfefcfcfcffffffff7ff1ff6ff1f77g14/1fffbf9f66ef5f57ff1fdfffffdfbfbfdfbfff6",
  "faf3f57ff1g33/efdg11/13f3ff1fffffff77bffbffff13ffffff77ff5f77fff3g14/dfdf7bbf3f73bff3f",
  "fff5bg19/b9ffbffffd7g16/d1ffdfdf77bff3fffff9ff9fd977df5dg12/df9bf9ffffffffbbfbf7bff1ff",
  "fbd9g10/7bg12/dfffddfffbg14/77df57efeaeb4ffff3ffffff6ff76dffffffdfffffdfdff9ffffffffee",
  "ab77f733fff351g18/efefedffffffdffbbdfffffff3ff5ffffffff7b3fbg14/d75f77f33bfbg13/b9b73b",
  "3bb73b719ffff59g19/b9fb9g12/"]

/-- Packed bitset 40 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask40 : Nat := sunMask% [
  "g35/9g41/bg35/dfffffdffff9g11/9g11/dfffff9fffffffdg33/bfffffdg11/bg13/dfffffdfffbfffff",
  "fff7ff77g11/7ffff77g17/7g12/dffffd7ffff777ff7g17/7g12/dg23/7fffff7fffff7fffffdfffffdg1",
  "08/5fff75g10/7dg25/3ff7g44/bffbdf7fff7f7fffbfffff7g11/bffffff77g27/bf3ffff77ff77fffff3",
  "g19/bg26/7g17/7g11/7g25/7g60/bff5fffffdfffffff7fffdfffffdf7fffdg14/bg20/7g31/dfffdffff",
  "fff7fff7g13/77fff75fffddg18/dg10/dffffff77ffff57ff57ffffddg24/dffffddffffff7fff1f3fff9",
  "g11/bfffff1g11/dg23/bfffff7f7fff5g17/bg17/dfbffff7fff7fffffff7fff55fffff77fff77g10/ddg",
  "24/7fffff5fff5g54/dg34/bdg12/dffffdg10/bg66/3g19/7fff3g23/3f7ffbbfffff7g11/bfffffffbg1",
  "52/bbg16/b9g34/bbg11/dg34/bg132/9g11/bfffffbfffffbffffffdffff9g11/dfffffffbfffbg43/bg2",
  "48/dg23/dg11/dg20/bff9ffbffbg23/bg11/bfffffdg132/7g17/7fffff7g114/dffffdg11/dg17/bg11/",
  "bfffff9fffffbg24/dffffdfffffdfffffbfffff1f3fff1g11/1fffffbfffffff7fff5g19/3fff7g23/bg1",
  "3/7fff5ffffff7ffffdffff557ffffdfffff7g11/dffff7f5ffff5g16/ddg16/5dg24/dfffdg11/1fffff9",
  "f77g14/1g11/df57ff9g11/bfdfffff7fff7f57ff1g47/bbg12/7ffffbfffff3ffffff7fff7ffffffbg22/",
  "bffffff7ffff7bg46/dfffffdff7fff3g10/d9f7ff5dg17/bg11/bfffff1ffffdbg10/7bg16/ddg22/dfff",
  "fffbfffffbg11/dg17/9g10/bbffffbfffffd9g23/dg10/bdfffffff3ff5ffffffff7g20/5g26/bfffff7f",
  "f1ffffffdg22/bdg12/"]

/-- Packed bitset 41 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask41 : Nat := sunMask% [
  "fffff9g29/9g13/bg53/bfffffffffdfffffdffff9g29/9fffffffdg51/bg13/dfffffdfffbffffffff7ff",
  "77g11/7g23/dg18/7ffff7g22/7g12/dg23/7g11/7fffff5fffffdg100/bfffffff7fff77g10/7g26/7ff7",
  "g47/bffffffff7fffbg24/77ff7ffffffffbg16/77g26/7ffffffffbg26/7g17/7g11/7g89/1fffffdffff",
  "fff7fff9fffff9f7fffdg53/bg13/dfffdg25/77fff77fffdg19/dg17/77g40/dfffffdg10/9f7fff9ffff",
  "fff7fffbfffff1g11/dfffffbg23/7g23/bg17/dg18/7fff5dffffff7fff7g11/5dg12/dg11/7g57/bdfff",
  "ffdg34/9dg16/ddg61/7fff7g11/3g19/7ffb3fbg17/7g27/bg160/b9g16/b9g448/dfffffdg47/bg47/bf",
  "dfffdg35/dg11/dffffffffbg11/bff9g29/bg11/bg137/bfffffbffffffff7fff7fffff7ffffbffffffff",
  "7g14/bg84/bg17/dg12/dffff9g48/dffffdfffffdfffffbfffff173fff9fffffb7ffff1fffff9ffffff77",
  "fff7g19/7fff7g41/5g11/dffff777ffffdfffff7fffffdfffffd7fff7f7ffff5g17/dg58/9ff7ff1f77g1",
  "4/1fffff9fffffdf57ff9fffffffdfffbfdfffff7fff7g53/bbg12/7ffffbfffffbffffff7fff7ffffffbg",
  "82/d9ffffdff7fff3g10/d9f7ff5dg17/bg34/7bg16/ddg22/dffffffbfffffbg11/dg17/9g47/dg10/bdg",
  "10/dg29/dffffffffbg56/bdg12/"]

/-- Packed bitset 42 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask42 : Nat := sunMask% [
  "g14/dg14/9ffdbf9g26/dg30/bg19/dfffffdffdf9fffff9g13/efffdfffff9fefffeg50/eefafffffffff",
  "8fafffdfffffffbffffffff7ff77g11/7efffcg16/7g19/d77f7feg22/6fffffffefffecg23/7ffdffffff",
  "ff3fffff1ffdff9g23/bg31/eg52/7fff75g10/6df7fff5ffffffff9bfffffffff3b76g40/7fffbffbd77f",
  "ffff7fffafffff7ffffffeffffaffffffeffefeg25/3b6g32/ebbffafffffffbg112/efeg19/5fffdfdfff",
  "f7ff7fffdfffdfdf7fffdg14/bdfffffffff7fff7g22/7g10/dfffffffdg128/7f3f1f7ffb9ffffffffbff",
  "bffffb1fffffffff7fdfffbfbg15/bfffff7f3g21/3fbg14/dffdfbg15/e7ffffdfff7ffffffddg10/ccff",
  "f7g10/dfffffffff7g37/efefffefeg18/5g33/b1g15/dffdffbb37g32/bg17/9399g14/bbf3g15/6eff7f",
  "ff1g14/9bdff3bag23/2fbfffffffb9fe9g11/dg137/9fffbffffffbfffffb9g20/dfb9g84/efffeag31/b",
  "bf9g50/bg15/8fffffffffbfbfffffbfffbf9fffefefffff9g11/dfffffffbfafag21/ag13/bfffffdfbff",
  "ffffdffdffffa8g24/efffecg13/bdffdfffffffbffbbg34/eg137/dfffff9g10/7ffffffdg10/7dg15/df",
  "fffbffbffbffbg23/bfffffffffdfbffff7dg132/3ffffff7ffff3fffbf3fffff3fffffbfff6ff7ffbffff",
  "fffffbfbfffffffffbfafag19/efafag14/e7g28/bffbfffffdfffffffff7fdfff3g10/bbf9ffbbfffff3f",
  "bg41/dfffffdffffb9ffffa1ffff75ffffffefff31fffffbfffffff7f7f5g13/bfffff7f6f7g21/eabg28/",
  "5dffff64ffdffdfffff7g10/ddefff6effff55ffffffffdfffffffdfffffeeg32/cfefefcfcg11/dffeffd",
  "g17/dfffbfdg21/bfffffbfffffbg55/bbf7g10/7fbffbg12/7fff7f77fff3g19/bbg34/bbffbg22/dffff",
  "fdf77fff3fffff9ffffd9ffff5g16/bf9fffffffffbg24/7bg16/ddg18/7fdf57fffbfbfffffbg26/dff9f",
  "ffffffffeabg30/efefedg10/bffffffff7ff5g29/5f77fb7g16/b9ff3b3g34/bfbdg12/"]

/-- Packed bitset 43 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask43 : Nat := sunMask% [
  "fffff9g13/efffffffff9fffff9g77/dfffffdffff9fffff9g17/dfffff9fefffeg50/effbg11/bg20/7ff",
  "77g11/7efffeg37/77fff6g22/7g12/dg35/bfffff9fffff9g23/bg31/eg35/efffcg12/7fff75g10/6g26",
  "/7ff6g42/7ffffbd77fffff7fffafffff7ffffffeffffaffffff6fff7g25/77g39/bg120/eg21/1fffffdf",
  "ffffff7fff9fffff9f7fffdg25/7fff7g23/bg17/dg128/7fff1f7fff9fffffff7fffbfffff1g17/bg19/7",
  "fff7g23/bg17/dg18/7fff5ffffffe7fff7g11/ceg24/7g45/cg11/9dfffffdg34/9g17/ddg61/7fff7g10",
  "/e3g16/eff7fff3g19/7g27/bg11/bg149/9g10/bfffffb9g22/bbg544/dfffff9g29/dg23/9fffffbg23/",
  "bg11/bg137/b3ffffbffffff3fffff3fffff3ffffbbg10/bg23/aag19/efffag47/bfffff9fffffbg23/9g",
  "11/bg41/dfffffdfffff9fffff177fff5ffffff6ffff1fffffbffffff77g21/df7fff7g52/5dffff4cffff",
  "fdg16/ddffff7fffff5dg16/dfffffeeg36/efffcg11/1ff6ff1f77g14/1fffff9fffffff77ff3g11/bfff",
  "ffff7fff7g53/93f7ff9fffffff7ffffbffff9bffffff7fff5ffffffbg16/dg42/bffffd7g16/d9ffffdf7",
  "7fff3fffff9ffffd9ffff5g18/9g34/7bg16/ddg18/77fff7fffffb7ffff3g29/9g47/dg10/bdfffffff7f",
  "f5g29/5f77ff7g17/9g41/bdg12/"]

/-- Packed bitset 44 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask44 : Nat := sunMask% [
  "ffd7g10/dg30/3g16/dg17/eg12/3g17/3fffffbffff9f9fffff9ffffffeg10/dfffffdbffffaafffffbg1",
  "1/bg14/bfbfffefdfffffffffcf8fffffffff8f8bff9fffffff9fff9fffffffb5ffdf8g15/9fb5g17/efff",
  "fffffbffdfffffeffbfdfffffe7g11/cg10/84ffff97g17/effdg11/bff9ffdff9fffffeg14/bffbfffffb",
  "g14/dg50/ag16/77g10/e6fffb37ffeffeff9bffff9bbbffffe2ffbf3g34/3ffffffbg11/eeffffe6fffff",
  "fffeffefff77ffffef6ffffffffeeg11/eeffff67fffff7fffe6g24/66ffe667ffffffffdfdfffffffffdf",
  "bfffffffffbfffff9f9g10/eg10/dfffffde9ffffebfffff9fffdfdg23/9fffaf9fffffbfffdff9fffff9f",
  "fdg14/3g26/dff9g11/7g11/5g11/bffffffffdff5fffffbg129/373ffffbbg16/b3fffffffff7fffffbfb",
  "fffffffffbfbfffbfbfff777ffbffffff77g10/33bg10/bbfffb3fffffbfffbb3bffffaafffff2g10/bg11",
  "/aafff7fffffffaffbbg11/bf2fff77g15/eb2eg14/ab2g17/37fffff7g27/bg17/bfffffbffffff1fffff",
  "77g10/9g16/b1fffffdfff9399ffffffffdf94g21/7effff2d1ff8ff8ffffffff9aa9fffafffff7ffffd7c",
  "5fffffffff2feffffffff8fc1g11/dg137/9g10/77ff9779ffffbfffffffff9ff9ff9fb9g20/df75g20/bf",
  "33ffdf3bfffffffff7fdffffbafffffeffffffffbffafff7ddfffe98ffffffffeffaffffffffbf9g10/7df",
  "ffeg26/dg14/df3bffffa8g16/33fffb19fffefaffff3bfffefffffbbffffeeg11/3fffee67ffffffffea2",
  "bffffffffdf03ffcb0bfffb9dffdffdffffe8ffdfa8g10/aag10/a8fffefdffcef8ffdbfdfffffffffbbbf",
  "fffffffcfedg20/cfag137/dfffff9fffdf9fffffffffbfdffff7dffff79g15/9fffffbfbffff7bfffffff",
  "ffdg11/df9fffffffff9f9g138/3g23/6fff7f3fff6f3fffafffffefffffbg11/afag21/afag11/efff3ff",
  "fffbffffb3fbg11/dg14/bffbfff7f9fffbfbffffffffbbfbffbbfffff3fbfff7fffffffdg33/bfdfffff9",
  "ffff80ffff11g10/54ffff53fffffffff6d5fffffdfffffdffff9ffff6f6fffffffff66g10/608g26/df5d",
  "ffff64ffdff6g11/7ffdfddffffe6ffff55ffeffeffdfffffffcfffffeeffffffffdf55g20/cf65ffcfeg1",
  "0/bddffffcbg14/afe8ffbfd9ffffefffffffffcffcffffffff9acffffaebffffdfffcecdg20/cfccg16/1",
  "3ffff5g15/bf1fffff77ffff91fffff1g14/dfddfffffbffffffffdf5dg20/9fffff9f93ffffddg10/dfff",
  "ffdcg11/cffff5dfff7ddg17/dfffffffffefffff77ffff65g10/75g16/edg11/dg11/cfffffffffef9fff",
  "df9fffff8fffffffffdeg17/eefffffbffffecfffffffffce8fffffffffcfcg11/bg40/7dffff315g15/b9",
  "ffff3b7fff71fffff57g10/5dg10/55fffb9fffffff"]

/-- Packed bitset 45 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask45 : Nat := sunMask% [
  "g14/dg30/3g16/dg17/eg12/3g17/7fffffbg124/dg11/dfdg15/dffdg40/dfffffe7g11/cg10/e4fffff7",
  "g17/effdg11/bff9fffff9fffffeg14/bffbfffffbg14/dg67/77g16/3fffffffff9bffff9bbbfffffbfff",
  "f7g34/7g18/eefffff7g11/eg11/6g21/eeffff6ffffff7ffff6g24/effff6f7ffffffffdfdfffffffffdf",
  "bfffffffffbfffff9g12/eg10/dffffffedfffffbfffff9fffffdg23/9g15/dffdffffffffdg14/3g26/df",
  "f9g23/5g11/bffffffffdff5g256/7fffffeg29/eg35/7g15/ef6g35/37fffff7g58/3g17/9g27/93f9g11",
  "/5g22/effff6d5ffbff9ffffffff9aa9fffafffff7ffffd7c5fffffffff2g10/8fc1g11/dg137/9g11/7g2",
  "3/9ffdff9g20/dff5g23/7g15/7fdg20/bffag10/ddg20/bf9g42/dg14/dffbffffb9g16/bbffff9dfffff",
  "effffbbg10/bfffffeg11/bfffefefffffffffeffbffffffffdf9bffdfffffffbdg14/dfb9g10/bag10/ec",
  "fffefdfffff9g15/bbbg10/eg23/ag143/9fffdf9fffffffffbfdg11/dg28/7g10/dg11/df9fffffffff9f",
  "9g138/3g23/efffffbfffff7fffag23/afbg21/afag15/7fffffbg19/dg14/bffbfffffdfffffbffffffff",
  "bffbffbffffffffbg11/dg35/dfffff9ffff80ffff11g10/dfffffdbfffffffff6f5g11/dffff9ffff6g11",
  "/66g10/64cg29/dfffff4ffdg14/7ffdffdg11/5ffffffffdg23/dff5g20/dff5ffdg12/bddffffebg14/b",
  "fe8g10/eg12/dffffffff9acffffafbffffdfffcecdg22/ccg16/bfffff7g15/bg14/7fffff3g23/bg10/7",
  "g21/bg25/dfffffddg11/cffffddffffddg17/dfffffffffefffff7fffff6g12/5g16/eg168/dffffb1dg1",
  "5/b9ffff3fffff71fffff5g11/5dg10/5dg12/"]

/-- Packed bitset 46 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask46 : Nat := sunMask% [
  "g14/dg78/bg23/bffff9f9fffff9g17/dfffffdg39/bfbfffffdfffffffffefafffffffff8f8fffdffffff",
  "fbg12/5ffdfdg15/dffdg29/dg10/dg18/eg10/ecfffff7g17/effdg14/9ffdff9g23/bfffffbg82/7g11/",
  "efffff3fffffffff9bffff9fbfffffefffff7g34/7ffffffbg125/dfffffffffdg19/dg10/eg10/dffffff",
  "edg11/dfffffdg23/dfffeg20/9ffdg41/dg14/7g11/5g11/bffffffffdffdg135/373ffffbbg16/b3ffff",
  "fffff7fffffbfbg15/bfbffff77ffbffffff77g10/33bg28/7ffffffeg28/eeg34/7g33/eg20/7fffff7g2",
  "7/bg30/1g17/bg27/9b99ffffffffdff7g22/effffadffffff9ffffffff9ae9g16/c5fffffffffafefffff",
  "fff8fc9g11/dg137/9g10/7ffffff9g14/dff9ffdfbdg22/75g62/bffafffffffffedg21/bf9g11/dg53/b",
  "8g16/bbfffb99fffefeffffbbg15/eg12/bg15/eabbg10/bbffcffffffbbfffdffdffffe8ffdffdg10/bag",
  "10/eefffffdffdff9ffdbfdg10/bbg10/eg23/ag137/dfffff9fffdf9fffffffffbfdfffffdffff7dg15/9",
  "fffffbfbfffffbg23/bfffffffff9f9g138/3g23/6fffffbfff6fffffag11/bg13/bg21/afag15/7fffffb",
  "g19/dg14/bffbfff7fffffbg10/bbfbffbbfffffffbfff7fffffffdg33/bfdfffff9ffff80ffff55g10/54",
  "ffffdbfffffffff6f5g16/dffffff7fffffffff66g10/62ag26/df5dffff64ffdg17/dfddffffeeffff57f",
  "fffffffdfffffffdfffffeg11/55g20/cfedffcg13/ddffffebg16/e8ffffd9g17/dg16/efffffdfffffcd",
  "g22/ccg16/bbffff7g15/bg20/3g34/7g21/bg25/dfffffddg11/dffffddffffdg18/dg22/dg11/7g41/dg",
  "11/9g41/efffffbfffffdg23/cg11/bg41/dffffb7g16/b9g10/71fffff5g11/7g12/dg12/"]

/-- Packed bitset 47 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask47 : Nat := sunMask% [
  "fff7g10/dg65/eg12/3g17/7g130/dg11/dfcg15/dff5g17/eg22/dg18/dg10/ccfffff7g17/effdg14/bf",
  "ffff9g29/bg14/dg67/7g11/efffffbffffffefffbg18/3g34/7g130/dfdfffffffffdfbfffffffffbg29/",
  "dg13/bfffffdfffffdg23/9fffffdfffffffffdff9ffffffffdg41/dff9g23/5g11/bg266/bb3g23/bg11/",
  "bg35/7g16/b7g17/7g17/37fffff7g58/1fffff77g10/dg17/dfffffdfff9b99g11/4g22/efffffdffffff",
  "8fffffffffaa9g14/dfc5fffffffffbg10/8ff9g263/efffffeg17/dffffd8g22/9g59/3bffffa8g16/33f",
  "ffffdfffffaffffbbg10/bfffffeg11/3fffff6g12/bg10/8bffff5fffff9dg11/9ffdfa8g10/aag10/aaf",
  "ffffdg22/bbg10/edg20/cfag143/9fffdfdfffffffffbfdffff7ffffffdg23/bg15/dg11/dfdfffffffff",
  "9f9g138/3g23/efff7f3fffff3fffffffffeg19/bg21/bfbg11/efff7g10/bffbg26/bffbfffffbfffffbf",
  "fffffffbffbg65/9ffffa0g16/7ffffff3g11/5fffffdfffffdg21/66g42/dfffff4ffdff6g11/7ffdffdg",
  "11/7fffffeffdg23/dff5g20/dffdffdg12/bddffffebg14/affaffbff9g14/cg12/acffffffbffffdfffc",
  "ecdg20/efdcg16/3g21/bf3ffffff7fffff7fffffbg23/bg10/7g21/bg25/dfffffdg18/dg23/dg16/7fff",
  "ff7g11/5g17/dg167/dfffff9g16/b9fffffbffff71fffffd7g22/ddffffdfffffff"]

/-- Packed bitset 48 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask48 : Nat := sunMask% [
  "ffdg11/dg30/bg47/bg23/bg132/b7ffdf9g15/dff5g17/effffffffbg11/bfdg18/dg10/acg23/effdg14",
  "/9ffdff9g29/bg65/ag16/7g11/efffff3ffffffefffbffffffbfffffefffff7g167/dfffffffffdfbffff",
  "fffffbfffffff9g10/eg10/dffffffebg11/dg29/9g27/dg41/dg14/7g23/bffffffffdffdg254/bb3bfff",
  "ffbfffffbg10/bg11/effff7fffffffbg22/7g35/7g17/37fffff7g27/bg17/bg12/1g17/dg17/dfffffdf",
  "ff9b99ffffffffdff5g22/effffedffffff8ffffffff9aa9g27/bg10/8fc9g149/9g10/7fffb779g14/9ff",
  "9ff9fbg45/bfbbffdg38/affffddffffdeg11/affffffffbf9g65/b8g16/bbffff99fffffeffffbbg16/eg",
  "11/bg16/bfbg10/abfffffffffbbg11/e8ffdffdg10/aag10/eefffefffffef8g16/bbg32/cfag143/9fff",
  "df9fffffffffbfdffff7ffffffdg15/9fffffbfbg27/dfdfffffffff9f9g138/3g23/efff7f3fffffffffa",
  "fffffefffffbg13/bg21/bfbg15/7fffffbffffb3fbg26/bffbfffffffffbg10/bbfbffbbg53/bfdfffff9",
  "ffffc5g16/5fffffd3fffffffff6f5g11/dg11/7g52/5dffff64ffdff7g11/7ffdfddg10/57ffeffeffdff",
  "fffffdfffffeg33/cfedffdg13/ddffffeg15/affeffbfddg14/eg11/bfefffffefffffdg29/ccg16/13g2",
  "0/bg20/1g14/dfdg45/dfd7fffffdg10/dfffffdg17/5dg23/dg16/7g17/5g17/dg35/9g21/dg19/efffff",
  "bg15/dfdfffffffffdfdg11/bg46/3g17/b9ffffff7fff79g17/ddg11/dg12/"]

/-- Packed bitset 49 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask49 : Nat := sunMask% [
  "ffdff9fffffbffdg14/9ffdbf9g17/dg39/bg19/dfffbfdff9f9fffff9g15/efdfffff9fffffefffffffff",
  "ag41/efafffffffff8f8fffcg19/b7ffdf9fffbff7ffff8dffdff5fffffffff6fffffefeffffffff9effff",
  "fffeg22/eg11/acg23/effdffffffffbfffff9ffdff9g23/bg47/dg23/8g16/7dg10/6ffff72dffeffeff9",
  "bffff9fbfffffecg39/7fdffffbdg124/dfffff9fffdbg18/9fffffdffffag10/dfffffda9g41/9fffefff",
  "ffffbg11/19ffdfdfffbff3ffbf1dff9f9bffffdg15/9g13/57g21/7fbffffffffdfddffdfdg130/351fff",
  "fb9ffffffffbffbffff91fffffffff75ffffbfbffdffdfffffffffbffffff71g21/3bbg21/bbg11/98ffff",
  "fbg10/1dg10/cefff3fffffffcff9bfbg44/afafffcfcfffffddg10/35g33/b9g16/bddg28/bfffffffffb",
  "fffffdfddffffffff9b99ffffb1ffdbf3ffbff3g16/effffacfff9ffcffffffff9acg28/afaffffffff9f8",
  "9g11/dg134/dbf9g10/3fffd731g14/dffdffdfbdfffffdg47/dg29/bffafc8fffffffffeceffffffffeff",
  "effffffffbf9fffffddg58/98g11/bffffbbffff99fffefeffffb9fffeg11/ecdffffaag21/aag11/abfff",
  "fedfffbbfffdffdffffa8g16/aag10/eeffffefffcefcffdffdg10/bbg32/cfeg137/dfffff9fffdfffffb",
  "fffffbfdffff7dffff7dfffff9fffffffff9fffff9f9fffffbg23/bfffffffff9f9ffff7g132/b3ffffbff",
  "ffff3fffff3ffefa2fff7b3fff6fffffaafffeefefffbg12/aag21/2fag14/e7fffffbg19/dffbffbffbff",
  "9ffbffbfff7fffff3g10/bbf9ffbbfffffff9g41/dfffbfdffff99ffff80ffff55g10/54ffffd3ffffffff",
  "f6f5g11/dfffecdfffff6g52/5dffff44ffdff5fffff7fffffdffdf5dffff4effff47ffeffeffdfffffdfd",
  "fffffccg32/cfcdffcfcg11/59ffffebffffffffbfffffbf48ffbfd9g14/efffffbffbffbfefffff6g53/1",
  "3ffff9fffffffffbffbffbf9g11/5ffffff3g14/dfdg39/9f9bffdfd7g16/99ffff9dfffff3fffff9ffff5",
  "1ffff5g16/bf9g34/3bg16/ddg20/df57fffff3ffef9bg20/defdffdff9g10/47g20/e66fffffffffcfddg",
  "10/9g11/ddg28/5ffffb77g14/db9ffffff7g22/7g12/dfffffffffbbf"]

/-- Packed bitset 50 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask50 : Nat := sunMask% [
  "g14/dg17/dbg59/bg23/bffff9f9fffff9g15/efdfffffdfffffefffffffffbg41/efbfffffffff8f8fffd",
  "g20/7g11/7ffffcfffdffdfffffffff7g25/eg34/ecg23/effdg14/9ffdff9g23/bg71/8g16/7dg10/6fff",
  "fffdffffffff9bffff9fbfffffeg40/7ffffffbdg124/dfffffffffdg19/dg21/dfffffdedg45/eg19/59f",
  "fdfdffffffbffff5fffdfdbffffdg15/dg13/7g24/bffffffffdfddffdfdg130/351ffffb9ffffffffbffb",
  "ffff91fffffffff75ffffbfbffdg12/bfffffff7g21/3bbg21/bg13/eg16/ddg10/cefff7g10/dg53/cfcf",
  "fffffdg11/5g33/bdg18/dg28/bg17/dfffffffff9b99ffffb1ffdff3ffbff3g16/efffffdg15/9acg28/a",
  "faffffffff9fc9g11/dg137/9g10/bfffffb9g14/dfffffdfbdg86/bffag32/bf9g177/dffdffffa8g28/e",
  "eg14/dffdg10/bbg32/cfeg137/dfffff9fffdg24/7dg15/dfffffffbfffffbg23/bfffffffffdf9ffff7g",
  "133/3g11/3fffff3ffeff2fffffbfff6fffffbg11/bg13/ag21/afag14/e7fffffbg22/bffbffbffdffbff",
  "bfff7fffffbg10/bbf9ffbbfffffffbg41/dfffbfdfffff9ffff81ffff55g10/55ffffdbfffffffff7f5g1",
  "6/dffffff7g52/5dffff64ffdffffffff7g10/ddffff6effff57g16/dfffffeeg32/cfcdffcfeg11/ddfff",
  "febffffffffbfffffbfc8ffbfd9g20/bffbffbfffffffeg53/13ffff9g12/bffbg13/5ffffff3g14/dfdg3",
  "9/9fffffffd7g16/dfffffdffffff7fffffdffffddffff5g18/dg34/7g17/ddg22/7fffffffffefbg21/dg",
  "19/eg33/eg13/bg11/ddg28/5ffffb7g16/b9g42/dg12/"]

/-- Packed bitset 51 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask51 : Nat := sunMask% [
  "fffff9fffffbg17/9fffbf9g57/bg19/dfffbfdffdf9fffff9g17/dfffff9g57/efbfffffffffdfbfffdg1",
  "9/b7ffffbffffff7ffff8g33/dffffffffeg34/bdg26/dffffffffbfffff9ffdff9g23/bg71/8g16/7dg10",
  "/6ffffffdffffffffdbg12/eg47/bdg124/dfffff9fffdg19/9fffffdffffbg10/dfffffdfdg45/eg19/19",
  "ffdfdffffffbffff9dffdf9bffffdg15/dg13/7g24/bffffffffdffdffdfdg130/bd9ffffb9g11/bffff91",
  "g10/dffffbfbg15/bfffffff5g21/bfbg21/bbg29/5dg10/ceg14/dg53/cfcfffffdg12/5g33/b9g18/dg4",
  "4/dffdfffffffffbbbffffb3g11/bg16/eg22/bg29/afag11/bg149/9g10/bfffffb9g20/dfbg89/c8g34/",
  "9g177/dffdffffa8g28/eeg14/dffdg10/bbg32/dg139/dfffff9fffdg25/dg15/dfffffdf9fffffbg23/b",
  "fffffffffdfbg137/b3ffffbffffff3fffff3ffffa2ffffbbfffefffffbbg10/bg12/aag21/afag21/bg25",
  "/bfffff9fffffbfffffffffbg11/bf9fffbfffffff9g41/dfffbfdffff99ffff81g16/d5ffffdbg11/7g16",
  "/ddfffff7g52/5dffff44ffdff5g11/dffffddffff4effff57g14/dfdfffffccg32/dfffffcfcg11/59fff",
  "ffbg16/58ffffd9g23/bg10/7g53/93ffff9g12/bffff9g11/5ffffff3g14/dfdg47/d7g16/d9ffffdffff",
  "ff3fffff9ffffd9ffff5g16/bfbg34/7bg16/ddg20/df77fffffbfffffbg26/dff9g47/dg10/bg11/dg29/",
  "5ffffb7g16/b9g42/dg10/bf"]

/-- Packed bitset 52 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask52 : Nat := sunMask% [
  "ffdg11/dg78/bg23/bffff9f9fffff9g17/dfffffdfffffeg63/8f8fffdg19/b7ffdf9g15/dffdg15/efef",
  "fffffffbffffffffeg34/acg23/effdg14/9ffdff9g23/bg47/dg23/8g16/7dg10/6fffff3dffeffeffbbf",
  "fffbfbfffffecg46/bdg124/dfffffffffdg19/9g10/ag10/dffffffeg42/9g11/bg12/9ffdg41/dg14/7g",
  "23/bffffffffdffdffdg139/b9g16/91g10/5ffffbfbffdffdfffffffffbfffffff7g21/bfbg22/bg12/8f",
  "ffffbg10/9dg10/cefff3fffffffcffdg53/dfdfffffddg11/5g33/bdg16/bfdg46/dfffffffff9b99ffff",
  "b1ffdg25/effffacffffffcffffffff9aeg28/bfbffffffff9fc9g149/9g10/7ffffff9g14/dffdffdfbff",
  "ffffdg83/ag10/deg11/effffffffbf9g66/cg22/ddfffffeg22/efffffeg35/eg15/dffdffffa8g16/aag",
  "10/eeffffeffffefcffdffdg10/bbg32/cfeg137/dfffff9fffdg19/dfffffdfffffdfffffffff9fffffbf",
  "bfffffbg33/9f9g137/b3ffffbg17/a2ffffbbfffffffffaeffffefffffbg12/aag21/bfbg15/7fffffbg1",
  "9/dg14/bffbfffffffffbg10/bbf9ffbbfffffff9g45/bfdfffff9ffff81g16/5fffffdbfffffffff6g13/",
  "dg11/6g52/5dffff64ffdff7g14/dfddffff6effff57ffeffeffdfffffffdfffffccg32/cfedffdg13/ddf",
  "fffebg14/bfc8ffbfddg14/eg11/bfefffffeg53/13g20/bf9g11/7ffffff3g14/dfdg45/dfd7g16/dffff",
  "fdg12/dffffddffff5g18/dg34/7g17/dg23/7fffffffffefbg21/dg19/eg23/7fffffffffcg13/bg46/bg",
  "17/bfffffff7g35/dfffffffffbff"]

/-- Packed bitset 53 in the quad geo6r11neg z certificate. -/
noncomputable def certificateQuadGeo6R11NegZMask53 : Nat := sunMask% [
  "fffff9fffffbg17/9fffbf9g57/bg19/dfffbfdffdf9fffff9g17/dfffffdg15/eg43/bfffffffffdfbfff",
  "dg19/b7ffffbffffff7ffff8g22/eg19/eg34/bdg23/effdg17/dff9g23/bg71/8g16/7dg10/6ffffffdff",
  "effffffbffffffbfffffeg42/dffffbdg124/dg29/9g10/bg17/edg53/bg11/19ffdfdffffffbffff1dg10",
  "/dg15/dg13/5g24/bffffffffdffdffdfdg137/b9g11/bffff91g10/5ffffbfbg15/bfffffff7g21/bfbg2",
  "1/bbg18/bg10/9dg10/defffbg10/dbg52/dfdfffffddg11/5g33/bdg16/bfdg28/bg15/dfdg10/bbbffff",
  "b1ffdffffffffbg16/efffffdg15/daeg28/bfbg11/bg146/dffbg10/3fffffb9g20/dfbffffffdg47/dg3",
  "4/d8g20/eg13/bg177/dffdffffa9g28/eg10/effffdffdg10/bbg32/dg139/dfffff9fffdg25/dg15/dff",
  "fffffbfffffbg23/bfffffffffdfbg137/b3ffffbg12/3ffffa2ffffb3fffffffffbfffffefffffbg12/aa",
  "g21/bfbg21/bg25/bfffff9fffffbfffffffffbg13/dfffbfffffff9g41/dfffbfdffffbbffff83g16/d7f",
  "fffd3g35/7g52/5dffff44ffdff7g11/dffff5dffff4effffffffeg11/dfdfffffccg32/dfffffdfdg11/d",
  "9ffffebg16/c8ffffddg34/eg53/13ffff9g12/bffff9g11/5ffffff3g14/dfdg47/d7g17/9ffffdffffff",
  "3fffff9ffff51ffff5g16/bfbg34/7bg16/ddg20/df7g11/bg89/bg12/dg33/bf7g23/7g35/dfffffffffb",
  "ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R11NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo6R11NegZMask3
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R11NegZMask4
private noncomputable def m8 : Nat := certificateQuadGeo6R11NegZMask5
private noncomputable def m9 : Nat := certificateQuadGeo6R11NegZMask6
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R11NegZMask7
private noncomputable def m13 : Nat := (sunMask% ["g3600/"])
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R11NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R11NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R11NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo6R11NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo6R11NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo6R11NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo6R11NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo6R11NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo6R11NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo6R11NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo6R11NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R11NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R11NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R11NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R11NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R11NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R11NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R11NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R11NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R11NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R11NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R11NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R11NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo6R11NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R11NegZMask32
private noncomputable def m37c0 : Nat := certificateQuadGeo6R11NegZMask33
private noncomputable def m38 : Nat := certificateQuadGeo6R11NegZMask34
private noncomputable def m39 : Nat := certificateQuadGeo6R11NegZMask35
private noncomputable def m40 : Nat := certificateQuadGeo6R11NegZMask36
private noncomputable def m41 : Nat := certificateQuadGeo6R11NegZMask37
private noncomputable def m42 : Nat := certificateQuadGeo6R11NegZMask38
private noncomputable def m42c0 : Nat := certificateQuadGeo6R11NegZMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R11NegZMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R11NegZMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R11NegZMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R11NegZMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R11NegZMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R11NegZMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R11NegZMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R11NegZMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R11NegZMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R11NegZMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R11NegZMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R11NegZMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R11NegZMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R11NegZMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [88365, 90902, 82033, 164235, 158853, 30956, 22408, 164264, 100621, 91395, 75679, 127113,
    158867, 119843, 129402, 50850, 54903, 119926, 136885, 152990, 40890, 127101, 82221, 52946,
    34759, 169986, 75822, 100700, 48171, 214887, 352, 433, 54994, 129930, 131708, 75785, 99642,
    51095, 35355, 163403, 154042, 302062, 9229, 256894, 27797, 119900, 163059, 211015, 22971,
    144434, 143062, 29925, 560, 83253, 226049, 170185, 173135, 75930, 76304, 261767, 129898,
    103455, 38587, 103948, 63817, 31444, 222029, 76802, 91046, 64493, 55352, 120298, 136687,
    101105, 129560, 183534, 175468, 64632, 64142, 120165, 80573, 28756, 76479, 211752, 86352,
    321714, 120592, 63961, 241192, 127461, 134617, 241041, 209122, 143093, 30330, 28169, 224056,
    37335, 10399, 248689, 38753, 48381, 163075, 91927, 30083, 86677, 85563, 181401, 76592, 53988,
    76246, 236593, 11103, 184616, 176346, 263223, 31652, 131120, 76425, 243044, 127544, 113824,
    183844, 100267, 120251, 51675, 55480, 51000, 1572, 1671, 235736, 134585, 23758, 184625,
    161278, 119076, 176463, 200876, 117920, 232017, 191690, 101047, 118068, 166287, 197358,
    135068, 265761, 160949, 34542, 11489, 41501, 51188, 100280, 147036, 238178, 156064, 161292,
    11563, 12152, 256903, 127753, 196622, 127766, 120666, 184226, 183621, 220113, 92250, 285195,
    57948, 57180, 56657, 92857, 160586, 48436, 55743, 127421, 1222, 109907, 159156, 160636, 28926,
    159206, 185259, 185264, 166719, 131906, 103831, 190108, 166740, 42225, 336662, 127498, 136700,
    191642, 166779, 191354, 53426, 31310, 219629, 23863, 120622, 38732, 248898, 80799, 89449,
    181481, 156029, 80848, 53270, 299533, 303246, 215454, 145548, 1980, 87047, 128150, 42305,
    198180, 191708, 191882, 226797, 34990, 92945, 189059, 58082, 203693, 176533, 13250, 192147,
    181728, 12646, 181562, 191919, 176604, 58332, 202612, 171337, 210655, 49712, 328071, 39531,
    175781, 148084, 152208, 175807, 138936, 130373, 191971, 68128, 115359, 226510, 106470, 191747,
    34001, 224184, 88782, 122561, 177077, 177093, 170897, 220338, 77667, 177449, 122720, 165882,
    192076, 59056, 67393, 224471, 3153, 112999, 128613, 165941, 54203, 127695, 102698, 128211,
    159226, 58742, 185967, 241294, 163461, 164076, 58119, 222404, 77039, 66104, 66743, 155951,
    163593, 159481, 132018, 104023, 87482, 295166, 130534, 81435, 160645, 184220, 3665, 143377,
    190297, 267499, 189167, 266104, 176944, 37727, 14641, 105406, 78360, 161754, 2863, 58836,
    132041, 279774, 58443, 105461, 105481, 243618, 58997, 91104, 166859, 109963, 166873, 68622,
    210872, 154355, 225147, 177365, 226931, 253409, 128509, 156313, 290670, 192204, 129667, 24684,
    122439, 191990, 249393, 66976, 253341, 128550, 173270, 195515, 42779, 14848, 156357, 270222,
    161830, 173920, 307508, 183654, 84378, 36099, 253144, 251830, 115502, 306228, 251166, 14002,
    221640, 191792, 175856, 59130, 90439, 37474, 128672, 78804, 159648, 77121, 77141, 163679,
    145615, 165971, 138385, 184169, 102449, 138446, 192134, 203239, 297703, 98875, 290807, 58164,
    89008, 192294, 66845, 4454, 58255, 232849, 147602, 192313, 105346, 192358, 88516, 191936,
    175773, 58934, 166346, 210718, 166383, 159263, 122400, 283117, 171456, 28600, 253302, 192006,
    253437, 119774, 106520, 67120, 32053, 282509, 177646, 171554, 173231, 177119, 171596, 146036,
    183673, 331888, 25879, 192368, 154405, 281502, 263009, 39700, 25939, 135350, 77845, 82714,
    4768, 284830, 114980, 170950, 160733, 106925, 192440, 253458, 163693, 192458, 325906, 192531,
    177674, 192553, 297822, 181929]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [192572, 111721, 258219, 309185, 334660, 177797, 340798, 267736, 323419, 266424, 249627, 186400,
    192597, 272526, 119806, 260980, 330401, 359058, 154572, 107221, 192707, 329965, 276614,
    184323, 171803, 192748, 350056, 278758, 184339, 319334, 346525, 308955, 221911, 346241,
    119645, 192797, 192819, 159961, 348274, 192862, 192870, 154616, 155366, 157047, 174139,
    304141, 174179, 291277, 327677, 84553, 209860, 304145, 107442, 220455, 149018, 192934, 119416,
    261985, 291298, 211559, 348292, 107476, 233416, 273239, 311145, 16768, 178339, 214145, 193033,
    167468, 282945, 167474, 178378, 195693, 113953, 79045, 110660, 273332, 175964, 333915, 287735,
    172783, 300587, 313918, 139853, 178546, 295443, 193215, 160063, 119032, 161436, 90730, 298099,
    149492, 332375, 295051, 149525, 52290, 174375, 313310, 291475, 79177, 123370, 309889, 190645,
    193235, 364126, 295518, 135423, 338685, 59334, 178742, 129769, 70990, 348353, 320910, 347757,
    326039, 193276, 59435, 274590, 348392, 287777, 193321, 6286, 268226, 283261, 305362, 123616,
    274816, 123684, 130608, 244898, 193420, 157509, 340359, 204637, 280370, 193548, 193571,
    324932, 193587, 268477, 329069, 193641, 330626, 332685, 135520, 363182, 301048, 217410,
    211260, 210519, 301770, 133873, 135589, 204674, 259681, 280574, 193765, 278222, 228437,
    157823, 131484, 87986, 189521, 179018, 195789, 288021, 317158, 295681, 193894, 191455, 124277,
    18126, 193910, 193935, 309159, 190003, 95704, 193941, 124328, 168309, 174601, 168357, 190825,
    168380, 150257, 351089, 329538, 26656, 233825, 187334, 72515, 301831, 321019, 248458, 269466,
    103293, 299073, 306967, 319090, 213288, 191130, 326225, 20416, 194502, 74077, 188093, 20470,
    301439, 199437, 194531, 188168, 197179, 348931, 194549, 350707, 265686, 200640, 288573,
    246354, 314365, 142224, 74379, 182857, 348475, 62579, 62620, 239997, 358076, 172571, 250208,
    143934, 232075, 197534, 288818, 246592, 151720, 142549, 194874, 194943, 321368, 97961, 97972,
    281375, 275837, 196109, 175205, 194991, 189917, 74942, 169614, 74967, 277886, 188459, 333308,
    195056, 195072, 75040, 195091, 182928, 240125, 322869, 35256, 281466, 85222, 195183, 318208,
    144121, 82015, 195210, 142962, 176262, 195235, 318876, 221409, 188585]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9064]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9064]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30942, 56, 27429, 127016, 9171, 52737, 33521, 126979, 75535, 54869, 22530, 83109, 89215,
    257553, 40940, 22782, 31061, 127082, 51084, 83148, 163380, 232091, 63512, 31325, 75996,
    111873, 55341, 83240, 215000, 275272, 33584, 9470, 127292, 55102, 501, 53922, 9863, 119967,
    80300, 120116, 242946, 120624, 127327, 52555, 38308, 261611, 85525, 120111, 56116, 111556,
    63603, 131672, 127973, 98518, 109705, 10479, 81065, 64285, 89404, 81034, 111122, 31584,
    251649, 86858, 35840, 75969, 85919, 120361, 89094, 111083, 87111, 10647, 82061, 76552, 83738,
    104450, 127452, 109640, 266018, 28064, 10909, 250933, 265249, 63404, 1265, 164607, 164609,
    85539, 120490, 155064, 83471, 33884, 56303, 134917, 31281, 203217, 10451, 76371, 56058, 23683,
    127708, 23279, 89703, 27900, 127386, 40476, 109773, 285134, 146881, 33909, 209160, 196219,
    56351, 76756, 226152, 1036, 1087, 226036, 31622, 224194, 112306, 83605, 41127, 170252, 165161,
    101121, 32222, 309559, 165273, 161609, 258194, 248775, 134959, 102666, 32485, 105693, 41098,
    155468, 38503, 160508, 103468, 109979, 33673, 32193, 156042, 117897, 159388, 156095, 98641,
    80843, 257344, 184911, 11540, 3336, 146931, 137436, 162404, 281763, 135081, 86393, 220107,
    121470, 121473, 121974, 173823, 243362, 131985, 161671, 15221, 135145, 135030, 138448, 115118,
    153187, 121653, 197023, 176566, 119230, 58522, 171392, 220234, 153370, 122423, 78560, 200408,
    123078, 14901, 176675, 81520, 105704, 189183, 15492, 114909, 4251, 58579, 122810, 59103,
    201742, 77902, 184587, 131715, 76781, 252685, 51151, 23875, 160538, 2153, 23553, 159046,
    196981, 166076, 90988, 173830, 284196, 77487, 115032, 340900, 156108, 122067, 100042, 252356,
    136721, 127861, 31927, 25570, 13279, 163516, 98911, 132008, 345588, 122204, 31957, 308848,
    106065, 15369, 267394, 191369, 114542, 155337, 235111, 339088, 32378, 36365, 14628, 67772,
    58344, 101778, 67954, 43560, 112768, 24627, 13597, 25723, 261303, 301672, 166387, 24643,
    263403, 278043, 159272, 78490, 314582, 121770, 53194, 343889, 147414, 129536, 3049, 24715,
    128563, 105605, 41896, 220302, 41915, 128576, 177055, 166455, 348532, 156636, 341681, 156427,
    177148, 110303, 156487, 175840, 300148, 172917, 99009, 32562, 272881, 90393, 4230, 211445,
    132179, 43025, 128643, 133852, 210248, 324886, 129723, 67599, 32615, 94283, 159721, 197030,
    90467, 311711, 177695, 181913, 78883, 285371, 139235, 85740, 250968, 82766, 139469, 178015,
    309437, 346219, 266852, 107237, 183078, 110556, 184363, 266165, 113199, 30587, 208161, 178389,
    91235, 44567, 186615, 103077, 178565, 280246, 157263, 5884, 139962, 178627, 94887, 363373,
    5965, 315502, 123359, 94946, 70883, 348573, 283181, 340930, 342415, 157356, 186862, 299713,
    59605, 182336, 309246, 289425, 270557, 190742, 197113, 45146, 193449, 153031, 193478, 162991,
    345142, 271730, 222988, 339439, 160201, 17785, 217400, 178947, 123977, 326079, 128843, 146204,
    140403, 157770, 72020, 72041, 239140, 281944, 239182, 134748, 290253, 145184, 305489, 346046,
    302882, 124399, 258071, 184442, 26695, 199240, 129002, 327953, 20413, 307020, 250110, 62318,
    341649, 142076, 37019, 213339, 180490, 110849, 208830, 260515, 129162, 126535, 199835, 314432,
    363815, 133450, 109214, 109217, 202113, 278587, 195132, 304900, 281447, 133487, 151844]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 40269, 27460, 112, 80345, 27492, 40813, 40279, 153148, 9240, 33660, 197583, 197258, 100727,
    23091, 22556, 33632, 230647, 161222, 28372, 38487, 127424, 38741, 10851, 30184, 170313, 63829,
    234884, 34484, 12068, 81139, 120774, 76912, 89221, 118891, 172728, 127402, 1591, 1499, 155478,
    271277, 137973, 54404, 177478, 27606, 103498, 89532, 100922, 54061, 104532, 55863, 64382,
    31808, 91719, 64230, 64244, 24321, 155637, 147045, 82568, 307521, 93691, 67672, 248945,
    240386, 156149, 148278, 272879, 4098, 67000, 67023, 153215, 13802, 12829, 77680, 122761,
    68330, 68360, 77916, 148411, 348083, 161346, 161373, 139477, 212149, 274552, 163807, 70780,
    160137, 17291, 157446, 71707, 45554, 350395, 140675, 290535, 7662]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9064]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22287, 40269, 80213, 9129, 40777, 40813, 27573, 244, 127033, 100727, 33660, 172801, 9240,
    170049, 23091, 197258, 35524, 22484, 54957, 22546, 231172, 209099, 246941, 75876, 320523,
    159328, 100922, 120796, 118891, 38711, 170980, 28372, 51153, 10851, 155478, 234884, 34484,
    230647, 327383, 27606, 203549, 111949, 36121, 10021, 104532, 10221, 23132, 31600, 832, 10574,
    131782, 137641, 190084, 155637, 119751, 159088, 54404, 120774, 24041, 325560, 119591, 4098,
    216114, 177476, 88723, 63347, 41119, 1068, 64382, 11003, 24313, 24321, 87158, 82568, 28867,
    207204, 241259, 38991, 230877, 114258, 111612, 13141, 275842, 147823, 32292, 67672, 248945,
    13287, 156149, 186190, 238086, 66826, 147917, 122383, 122387, 14791, 313067, 78440, 41873,
    67000, 13802, 122761, 236349, 121904, 123312, 160752, 148409, 348093, 184764, 274552, 149436,
    160137, 241815, 358505, 157446, 271757, 273591, 45554, 124086, 242087, 290535, 62193, 346456,
    202148, 137125]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [40269, 27460, 112, 143009, 31021, 100727, 164329, 137153, 35524, 197258, 231172, 246941, 27837,
    159328, 23903, 209099, 54957, 104430, 38936, 188702, 118891, 38340, 34773, 30184, 173084,
    48269, 127424, 51153, 170313, 188675, 155478, 234884, 184883, 49608, 143133, 162660, 119591,
    63347, 36121, 104532, 10236, 34484, 686, 173139, 1706, 285095, 56305, 173734, 226324, 173802,
    325560, 236891, 111612, 115070, 173600, 177478, 99078, 119978, 9496, 41119, 1068, 89423, 832,
    11003, 164491, 31825, 119751, 28867, 128066, 114258, 133683, 13141, 147823, 92977, 240386,
    215765, 238086, 147917, 101717, 223621, 105529, 13640, 159610, 67000, 34407, 66328, 147743,
    122763, 195551, 114962, 198136, 165135, 121904, 24226, 123312, 220392, 160752, 340757, 159751,
    348093, 177920, 212149, 52645, 263983, 32783, 190556, 149436, 163807, 146066, 140217, 157446,
    123782, 278198, 124086, 242087, 7662, 168475, 141891, 62192, 20443, 255280, 20614, 264876,
    136060, 113562, 202148, 137125]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27460, 30942, 27429, 9171, 33535, 75535, 54869, 136146, 170263, 40940, 31061, 214872, 130256,
    246941, 31021, 209099, 164329, 51084, 55341, 34773, 22556, 27837, 127292, 33584, 9470, 80354,
    53922, 137153, 164377, 501, 252600, 9863, 175638, 37653, 85525, 120116, 1207, 172732, 52555,
    55102, 1048, 30184, 109705, 170313, 188702, 119978, 104140, 104450, 37938, 38936, 309379,
    10909, 302516, 22786, 164764, 104430, 10479, 266018, 89423, 181379, 173084, 111083, 250929,
    265249, 83738, 127708, 224194, 120490, 686, 23175, 29977, 261611, 63396, 159328, 55967,
    164682, 127444, 109640, 76113, 188675, 64230, 340971, 173139, 170284, 23578, 164908, 272817,
    154241, 56303, 121579, 243362, 76756, 127402, 203217, 127424, 52979, 10850, 112067, 160508,
    170352, 81063, 89703, 91719, 27900, 183832, 99924, 309559, 165273, 143133, 258194, 66025,
    341805, 41098, 226152, 41119, 76348, 64029, 10055, 183861, 23323, 165161, 170432, 114216,
    66475, 80843, 3336, 1805, 2378, 185238, 161611, 165306, 219769, 133639, 11850, 121146, 147794,
    176574, 110087, 105379, 24947, 77869, 131715, 51151, 38503, 41246, 134931, 160538, 2153, 1486,
    170252, 190074, 1706, 114303, 189932, 155709, 215415, 56261, 143172, 23638, 111612, 29109,
    115032, 305021, 92977, 115070, 93036, 177295, 153187, 147930, 106065, 185727, 215818, 58456,
    226470, 41805, 173845, 29183, 25723, 171392, 13640, 154386, 138299, 66236, 207518, 171509,
    24715, 127676, 143254, 200408, 81464, 215592, 147743, 189183, 175840, 171686, 136770, 82478,
    99078, 67547, 77902, 1087, 103468, 31825, 232980, 43192, 340900, 15221, 115054, 240383, 14261,
    58056, 122925, 14311, 198212, 114484, 13279, 98911, 93066, 263284, 98936, 118222, 114542,
    32378, 98960, 256340, 90285, 206638, 138673, 121716, 13593, 54172, 14741, 105529, 24643,
    263403, 274891, 121770, 49740, 106506, 42760, 177055, 127907, 294864, 195391, 121844, 144565,
    87605, 118395, 265782, 341681, 156427, 290977, 38114, 177138, 77680, 192055, 285210, 87352,
    177152, 287367, 190160, 77040, 300148, 172917, 99009, 166627, 90351, 133813, 272881, 195551,
    114962, 43025, 43791, 300268, 25027, 165135, 324886, 129723, 220392, 340757, 275857, 311711,
    340999, 211485, 162821, 181913, 139293, 82766, 139469, 211725, 267839, 171787, 195583, 348266,
    178165, 52645, 5382, 212205, 266165, 280114, 263794, 210328, 116624, 304165, 195654, 278535,
    193135, 330551, 238781, 79094, 149436, 317611, 163807, 149484, 178627, 247820, 5965, 283177,
    319018, 143454, 355730, 132659, 351876, 182336, 123493, 143584, 135466, 197111, 157446,
    290232, 304274, 193449, 324340, 6703, 281869, 222988, 339439, 149822, 354881, 160201, 326079,
    278198, 343197, 130150, 135573, 124078, 72020, 72041, 157869, 187148, 228584, 140721, 248065,
    291998, 7662, 168475, 79463, 292669, 199242, 195948, 327953, 62318, 341649, 37019, 329847,
    208830, 279230, 151422, 172539, 264876, 21322, 50114, 305169, 180755, 197550, 347569, 21661,
    199835, 117545, 206164, 313328, 109160, 109214, 332328, 358393, 182984, 325697]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [9064]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9064]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [56, 112, 126979, 9142, 143009, 83109, 52724, 109534, 127082, 27579, 119815, 163380, 22782,
    31325, 75996, 83240, 40967, 23206, 48269, 242946, 76552, 111556, 215000, 120624, 98518, 23683,
    196594, 127313, 118891, 50238, 1068, 10451, 85919, 64426, 129974, 34274, 9496, 88664, 63603,
    31281, 63781, 23903, 85539, 91749, 279015, 315108, 185459, 209160, 134917, 89404, 81034,
    41371, 103510, 76371, 28064, 164607, 164609, 35840, 34484, 129477, 109773, 119101, 285095,
    56343, 51153, 164716, 10236, 23279, 31622, 86858, 236065, 112306, 32193, 76072, 82260, 89594,
    196981, 32222, 51729, 119751, 11540, 28865, 128010, 56305, 162404, 271129, 162660, 173802,
    31957, 165718, 78490, 3049, 114909, 224908, 31107, 119953, 38308, 63347, 76781, 252685,
    164660, 1036, 63804, 31584, 109979, 155478, 75969, 83592, 164491, 41127, 184911, 275800,
    226324, 236861, 54086, 173753, 251140, 121974, 114258, 173830, 133683, 102666, 284196, 122067,
    100042, 135030, 127861, 163516, 238086, 132000, 345588, 2756, 267394, 101778, 67954, 278043,
    159272, 314582, 238132, 129536, 105605, 220302, 41915, 78560, 156346, 34407, 81520, 66328,
    176698, 110303, 156487, 15492, 106725, 211445, 59103, 177478, 210248, 24226, 32615, 159702,
    159751, 90467, 250968, 178015, 322117, 107237, 183078, 267948, 157154, 174345, 5884, 94946,
    340930, 157356, 186862, 364110, 270557, 140217, 309998, 345142, 351614, 146204, 242087,
    129002, 141891, 180240, 250110, 20614, 180490, 246370, 136060, 347520, 113562, 202148, 151844]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [9064]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9064]
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, -2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [88365, 30942, 126979, 158853, 127059, 33535, 164264, 31061, 127091, 246941, 209099, 163380,
    119823, 158867, 54911, 22530, 214827, 143009, 127082, 34274, 51084, 214887, 127313, 33584,
    48269, 118891, 23206, 63347, 9496, 158976, 501, 160905, 163403, 83240, 160476, 210845, 51095,
    242894, 100235, 111903, 242946, 176297, 143060, 35283, 144434, 134871, 173121, 1339, 83738,
    101105, 111556, 127452, 109640, 30186, 91923, 23683, 28064, 11103, 176316, 41119, 10574,
    129477, 129974, 224056, 10399, 23578, 154007, 120606, 76802, 183534, 155478, 176357, 27900,
    34484, 120292, 250929, 120251, 131715, 51151, 1207, 51153, 38732, 23875, 81063, 164607,
    134886, 11018, 11033, 155257, 31805, 109705, 164609, 119582, 176346, 188667, 120451, 127386,
    170337, 111083, 36121, 38503, 224194, 35840, 678, 173139, 84088, 86321, 136687, 41246, 1068,
    160538, 160508, 164491, 10094, 237902, 53990, 155264, 76792, 41253, 1671, 120588, 55747,
    52979, 89703, 120333, 127708, 89423, 135068, 88974, 203848, 109893, 65088, 25105, 156064,
    64930, 54065, 226324, 127766, 133637, 127642, 135081, 131962, 11220, 41722, 129990, 173802,
    114258, 172759, 176496, 173830, 297694, 92857, 317118, 127536, 127561, 127421, 109979, 159350,
    165145, 81111, 32222, 11517, 119751, 164889, 164908, 272817, 176463, 161067, 98641, 159156,
    165273, 243138, 152748, 64923, 2359, 2378, 56303, 165306, 56305, 173734, 128021, 163132,
    54086, 258194, 251140, 248775, 40385, 173776, 81312, 102648, 166287, 165562, 120544, 165174,
    159046, 156042, 89959, 51188, 85597, 261394, 247278, 160566, 160636, 161609, 230877, 121481,
    101047, 121146, 127525, 133683, 111612, 56671, 213740, 321451, 173753, 131985, 162755, 147500,
    161661, 34990, 203756, 240383, 176521, 14311, 176541, 35003, 13287, 177301, 345588, 78289,
    197023, 176566, 106065, 198270, 143381, 148289, 4572, 231777, 102759, 338072, 148004, 93174,
    211080, 93823, 101778, 165638, 121712, 112768, 176988, 59009, 166886, 173884, 14791, 24643,
    263403, 127893, 3049, 127676, 127907, 166457, 132506, 177077, 39621, 89831, 34407, 77667,
    66328, 165069, 177449, 147743, 177152, 156467, 176698, 240262, 4230, 43004, 135350, 181870,
    24185, 135366, 160964, 93471, 77902, 121918, 177196, 138385, 25408, 90121, 177232, 284196,
    105952, 15221, 115054, 226836, 138469, 127861, 88996, 93036, 163461, 215765, 163516, 176853,
    98911, 156138, 235015, 43806, 147930, 57331, 192349, 213746, 303751, 58299, 176906, 138146,
    176917, 176604, 3673, 176613, 128336, 105379, 32378, 131415, 3754, 175728, 135051, 41805,
    138253, 253042, 25664, 267646, 200379, 13593, 59038, 3991, 226931, 177619, 106341, 210001,
    226625, 13620, 39568, 343889, 43627, 177039, 131205, 78560, 200408, 137892, 4165, 291031,
    177055, 112897, 121846, 175676, 173920, 176661, 341681, 33800, 203371, 305919, 13861, 177148,
    176675, 320264, 189183, 106702, 114909, 99009, 285242, 106725, 81546, 53510, 133802, 272881,
    115572, 211445, 154422, 132620, 112995, 128613, 102574, 216141, 39126, 177476, 43025, 136770,
    43791, 293303, 347636, 67525, 210248, 201742, 25999, 220392, 37373, 135123, 222308, 13279,
    177295, 164059, 281803, 251690, 4479, 161690, 105372, 166797, 33761, 156217, 25662, 177525,
    128441, 138865, 42530, 90285, 54172, 14741, 171392, 159263, 128509, 128550, 90303, 192213,
    32464, 78639, 28631, 156427, 177436, 146036, 224392, 236785, 177462, 247656, 24978, 176745,
    25027, 128672, 82292, 165971, 160735, 197052, 311711, 296465, 300420, 278903, 325906, 211485,
    177674, 177695, 192557, 156867]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [181927, 78904, 26046, 177786, 265442, 177797, 177808, 336831, 197063, 177888, 36497, 35064,
    4953, 250968, 115944, 15831, 238535, 345771, 307640, 244126, 157013, 260980, 177952, 177978,
    177987, 178015, 82776, 90514, 175875, 167055, 174036, 346219, 171787, 346795, 178131, 192748,
    211511, 178149, 107237, 278758, 270388, 263700, 69940, 178165, 16224, 167154, 52645, 359218,
    154616, 212205, 174149, 178213, 171868, 167292, 345891, 321531, 174166, 174189, 359736,
    113199, 118604, 337876, 178378, 178400, 294139, 342856, 263956, 355069, 348322, 16933, 227850,
    157154, 174319, 160000, 5699, 178533, 178550, 345981, 178565, 347429, 82841, 26184, 227931,
    149436, 94772, 237800, 178623, 161450, 331511, 163807, 178627, 347742, 278557, 278632, 191303,
    298152, 351843, 319018, 178691, 178704, 59280, 178732, 295518, 40582, 186862, 178742, 86117,
    70957, 129782, 71010, 128732, 298194, 17382, 296551, 271515, 178796, 123478, 135447, 44833,
    364110, 304247, 59547, 178822, 123493, 178842, 146147, 178863, 157408, 99290, 196395, 178870,
    358505, 178889, 135466, 45043, 178912, 305362, 264213, 197111, 157446, 309048, 135472, 130608,
    217138, 224591, 231070, 327747, 145422, 146495, 256627, 335686, 309977, 157509, 157525,
    271666, 306028, 17677, 317133, 222988, 336675, 268445, 314029, 217288, 233733, 347768, 225344,
    329069, 178947, 236929, 301048, 7078, 160208, 146204, 130148, 287981, 128880, 135573, 135589,
    124086, 341310, 315617, 280591, 341960, 347780, 72020, 320964, 189521, 179071, 242087, 132898,
    162363, 140694, 124254, 280663, 228599, 364391, 158052, 168309, 174601, 168336, 179126,
    326754, 158106, 7555, 291998, 124399, 310587, 60152, 132977, 217762, 7699, 347844, 292024,
    124419, 344829, 259828, 152424, 212808, 217837, 174665, 317954, 269466, 199242, 129002,
    182706, 277693, 180240, 327953, 142017, 330098, 246228, 180362, 255309, 62318, 341649, 260333,
    113365, 180393, 191153, 20614, 142089, 224011, 97668, 37019, 304794, 180460, 180476, 180490,
    251575, 180512, 180534, 232342, 118738, 110846, 194644, 246370, 180592, 180620, 329847,
    208830, 169455, 240782, 194678, 296282, 74475, 346417, 172466, 359407, 255515, 180675, 50530,
    347902, 30833, 50114, 180688, 180709, 97932, 364052, 219067, 27197, 126442, 40121, 264887,
    334584, 129173, 180755, 332282, 266647, 307177, 180847, 180860, 180892, 151738, 180927,
    180938, 347569, 213569, 260619, 199835, 74742, 223396, 304868, 321368, 169574, 347908, 334246,
    347934, 111481, 229816, 342002, 266808, 50597, 246734, 181125, 181142, 240071, 169676, 113572,
    88275, 181167, 29721, 175242, 176233, 181237, 175257, 98166, 99497, 169834, 129244, 335156,
    35256, 202148, 181260, 175296, 53890, 137125, 82001, 126941, 182984, 129370, 188569, 126968,
    136134, 210594]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [32, 40269, 27429, 22287, 90902, 27483, 9129, 9171, 91395, 75535, 54869, 100631, 129402, 30997,
    164235, 89215, 127033, 52737, 34759, 164329, 30040, 119843, 40940, 172801, 127113, 75822,
    52946, 22782, 232091, 104162, 109534, 119900, 131708, 83109, 433, 129930, 53922, 31325,
    127292, 23091, 119967, 85525, 55102, 154042, 75930, 163059, 9863, 261767, 22786, 27606,
    302062, 231172, 120111, 9512, 76425, 103948, 129387, 75996, 170980, 234884, 120259, 230647,
    181405, 120116, 129898, 183173, 267342, 196594, 279015, 120165, 215108, 9470, 31281, 103455,
    10021, 1222, 76619, 10221, 23132, 241041, 76552, 266018, 63817, 33673, 120470, 120490, 155064,
    109773, 170001, 76781, 120624, 1572, 129560, 832, 64257, 89094, 40476, 170252, 248689, 121497,
    75876, 131672, 38480, 197358, 222238, 10851, 31584, 134617, 31622, 10909, 42029, 325560,
    119591, 134585, 226152, 64285, 127973, 104450, 120403, 63961, 64493, 80795, 64632, 10451,
    117863, 76371, 219633, 23279, 226036, 184616, 112306, 85539, 83471, 86679, 55480, 155662,
    154241, 156095, 3336, 65764, 34371, 327383, 257080, 162404, 196622, 247332, 56343, 87055,
    48695, 134951, 232017, 135030, 41098, 76758, 120434, 23679, 76223, 10479, 1087, 2153, 1486,
    104532, 82260, 89594, 156029, 207053, 176383, 65348, 220107, 171279, 121470, 197445, 196975,
    121974, 42305, 92250, 128172, 57156, 121579, 166779, 65593, 243870, 13141, 128211, 189059,
    32292, 122121, 121653, 196236, 135230, 128321, 184220, 190297, 189167, 78360, 183321, 67954,
    210718, 225787, 290670, 166387, 78440, 121750, 129667, 133774, 41873, 220302, 306228, 175856,
    122810, 181899, 51675, 76592, 55743, 1036, 23863, 103468, 24313, 181481, 117897, 92075, 53070,
    28865, 87015, 128010, 159206, 247099, 41627, 38991, 224461, 122016, 115032, 275842, 161671,
    147794, 147823, 138446, 136721, 203239, 207259, 153606, 290807, 77039, 66104, 238086, 2747,
    89786, 4408, 31957, 147917, 308848, 267394, 143223, 14493, 147602, 51505, 105346, 133751,
    267499, 110119, 240302, 37727, 235538, 49638, 122383, 122387, 25723, 87330, 171456, 129658,
    42666, 313067, 42700, 278043, 121770, 123040, 122476, 253341, 129536, 303409, 128563, 105605,
    41896, 48840, 128576, 147439, 251166, 221509, 14105, 224908, 54197, 59130, 128643, 30567,
    147747, 78804, 32158, 32615, 160752, 348093, 297822, 139251, 159935, 186449, 160989, 82766,
    329965, 201351, 266852, 307703, 113159, 350056, 183078, 256461, 175927, 139619, 302267, 32783,
    174333, 193214, 183386, 123359, 123370, 135401, 71032, 287777, 264199, 268226, 143584, 140217,
    190742, 123616, 291872, 289517, 340359, 360707, 17644, 345142, 193548, 271730, 160201, 330626,
    123977, 307975, 124026, 259681, 346046, 258071, 145206, 163185, 184442, 348066, 248458,
    136454, 299073, 338966, 141891, 188093, 250110, 312547, 188168, 194586, 272139, 344667,
    213339, 251486, 97777, 182857, 324797, 34117, 175173, 143934, 80023, 126629, 142476, 136060,
    133450, 278587, 133487]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [56, 40777, 246893, 9157, 219410, 127016, 119926, 257553, 75679, 82221, 111873, 54994, 200178,
    35524, 158934, 85919, 158886, 111538, 120796, 48171, 28351, 80300, 297373, 320523, 9212, 9420,
    215000, 38711, 86858, 76479, 12153, 54404, 100727, 83148, 160586, 134917, 27881, 241192,
    184893, 265249, 65069, 146881, 281763, 33838, 35518, 256894, 56116, 100922, 219629, 120618,
    10048, 32193, 89133, 2255, 155643, 159088, 36156, 1810, 82568, 183621, 24041, 215391, 102666,
    77487, 67672, 153187, 25622, 186190, 191919, 36365, 105406, 87566, 253409, 301672, 220234,
    159272, 118305, 4098, 24715, 32562, 58579, 236349, 59103, 123312, 90467, 148409, 300363,
    184764, 315290, 182226, 52290, 94946, 128700, 123440, 270557, 271757, 124105, 163036, 103293,
    62193, 110776, 302349, 346456, 308500, 363815]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [56, 40777, 30956, 52724, 257553, 31021, 75679, 82221, 137153, 41073, 54994, 35524, 252600,
    63512, 85919, 560, 100621, 48171, 158886, 80300, 86858, 37335, 162660, 83148, 215000, 320523,
    159328, 104430, 184879, 12152, 99642, 34775, 160586, 134917, 91046, 175468, 170313, 23903,
    28756, 76479, 184883, 211752, 265249, 49608, 146881, 66525, 24947, 99078, 165135, 35355,
    256894, 56116, 38587, 164682, 241192, 219629, 120622, 63969, 38936, 31444, 32193, 165161,
    2255, 41501, 184911, 185259, 263326, 183621, 102666, 115188, 105406, 3893, 105529, 253409,
    220234, 159272, 173270, 195391, 118945, 67393, 114962, 127938, 170950, 123312, 227069, 159721,
    159751, 90467, 183952, 52290, 94946, 270557, 45146, 6703, 302882, 103293, 62192, 151324,
    363815, 151844, 195235]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27448, 246893, 40777, 40281, 9157, 127016, 22398, 37563, 219410, 117778, 22627, 52724, 85919,
    119926, 158886, 83148, 111538, 35524, 80300, 229956, 40313, 320523, 9420, 297373, 1648, 38711,
    55643, 64426, 155841, 12153, 54404, 201, 164310, 260689, 215054, 27881, 127360, 37335, 65069,
    219937, 93600, 131739, 120670, 24041, 163144, 13609, 22854, 9212, 33838, 35518, 160580,
    134917, 252685, 28722, 127356, 56116, 164682, 63969, 10048, 32193, 41501, 159088, 54643,
    82568, 127616, 102666, 13193, 122886, 186190, 339102, 272868, 301672, 118305, 4098, 222596,
    207518, 58578, 236349, 24947, 123312, 183354, 295207, 300363, 315290, 94946, 128700, 195761,
    132943, 163036, 228676, 269527, 21203, 355298]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27448, 9157, 40281, 22398, 127016, 90939, 54893, 82221, 37563, 219410, 22821, 117778, 52724,
    33838, 41073, 75689, 111538, 229956, 9557, 158886, 320, 63512, 40313, 104430, 76479, 184601,
    75734, 63281, 9611, 181292, 297373, 127356, 1648, 159328, 741, 64426, 54404, 127938, 48171,
    38587, 55643, 37335, 65069, 49608, 31854, 303620, 93600, 120666, 24041, 112553, 25546, 226996,
    9212, 75908, 35518, 160580, 28722, 164682, 219629, 63969, 23466, 10048, 33856, 64111, 35585,
    165161, 41501, 159088, 82568, 127616, 128057, 102666, 181455, 92892, 163144, 13193, 92293,
    118194, 4427, 183296, 87566, 105529, 272868, 118305, 274891, 222596, 207518, 67393, 24947,
    82714, 123312, 103016, 183354, 295207, 184723, 140003, 182259, 132659, 348162, 132941, 163036,
    110776, 269527, 21203, 339626]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [29817, 90902, 40281, 9142, 27483, 9129, 48200, 22408, 75535, 30956, 91395, 54869, 90939, 30042,
    50850, 129402, 164329, 100621, 40940, 34759, 158886, 75822, 143033, 52946, 82221, 48171,
    52724, 104162, 129930, 75908, 9540, 131708, 34775, 41073, 75934, 40967, 9863, 127292, 9782,
    63512, 164377, 29925, 22786, 163059, 80354, 302062, 560, 54893, 181292, 129890, 76113, 154017,
    40978, 181369, 184601, 120165, 129387, 9611, 63969, 117862, 63817, 236065, 279015, 120351,
    29977, 64426, 164682, 103468, 184616, 64232, 99666, 119953, 63281, 75996, 137153, 252600,
    1087, 23903, 38936, 23132, 76654, 10909, 82135, 120490, 206327, 261611, 120116, 28722, 159328,
    89404, 129560, 170313, 23466, 266018, 183832, 181401, 183844, 170284, 37335, 9470, 38587,
    104430, 236593, 55480, 154241, 128010, 162660, 215688, 175722, 35355, 200884, 41098, 197358,
    63781, 2153, 10236, 226036, 64111, 170252, 3336, 12152, 164660, 104450, 76619, 37938, 1713,
    49608, 41501, 109905, 215415, 247332, 109943, 121579, 236891, 165542, 307480, 115032, 189059,
    34021, 15571, 55743, 219629, 103510, 134617, 114157, 183204, 89449, 165161, 102585, 104587,
    189932, 309559, 89659, 243291, 98573, 66525, 120666, 127498, 119591, 166779, 181455, 112553,
    284321, 66049, 25546, 13193, 290807, 164076, 181712, 58119, 222404, 77039, 102736, 238086,
    196236, 308848, 98936, 226566, 190299, 189167, 110119, 58836, 13640, 274891, 249393, 173270,
    138705, 173231, 190331, 89056, 175455, 25879, 181813, 24147, 166618, 165932, 24947, 224908,
    127953, 99078, 165135, 283153, 184587, 76592, 55967, 23863, 120622, 80795, 136913, 188675,
    1684, 1706, 164815, 209218, 2255, 147019, 28865, 171096, 275800, 155749, 165353, 263326,
    42305, 66025, 243362, 37386, 177255, 156108, 92892, 138446, 203239, 118190, 211314, 98875,
    36274, 263284, 226407, 66104, 300133, 135191, 186230, 115188, 138505, 58200, 2756, 181749,
    100407, 118218, 160645, 105406, 3737, 58443, 295182, 171386, 138936, 105529, 135292, 290670,
    129658, 110243, 238132, 138281, 207518, 191747, 67175, 266980, 186276, 215592, 171596, 181606,
    84376, 122720, 122763, 172917, 24901, 136325, 137011, 181623, 251166, 118945, 119282, 67393,
    195551, 114962, 314885, 181881, 127938, 25000, 198136, 93425, 81629, 59130, 30567, 165104,
    164091, 24226, 78804, 77143, 145607, 12962, 329764, 278867, 238322, 183921, 338100, 181913,
    192572, 177724, 356601, 139293, 192597, 212024, 340497, 82766, 139469, 181968, 329965, 295304,
    263669, 113159, 148901, 266165, 175923, 308974, 220455, 312138, 261985, 192947, 356894,
    333888, 193135, 291400, 348001, 238781, 139837, 328286, 330319, 174345, 160063, 107741,
    224565, 5892, 332375, 295051, 175987, 5965, 220619, 103111, 123370, 146066, 29456, 152319,
    182259, 59334, 212386, 189420, 182293, 157373, 132659, 320910, 351876, 238823, 182336, 6278,
    238993, 123616, 291872, 337086, 157660, 160201, 53668, 326079, 351614, 307975, 174489, 259648,
    182432, 270032, 356282, 241854, 72450, 132941, 248065, 258071, 184442, 7772, 269440, 326225,
    255280, 182774, 189808, 338446, 255399, 182857, 102070, 142282, 175173, 208961, 209949,
    319883, 182916, 169708, 325318, 144121, 297172, 293136]
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 56, 40269, 27429, 27460, 9171, 119843, 164239, 30997, 31021, 214872, 27579, 34164, 54994,
    232091, 127113, 22782, 120111, 261767, 109534, 433, 170001, 154042, 1468, 83109, 55102, 10021,
    10221, 120259, 31281, 103948, 173084, 99642, 85525, 76552, 76781, 120624, 1572, 120403,
    175468, 188702, 76479, 82260, 156095, 48436, 38480, 91046, 64632, 10451, 28756, 832, 183173,
    83471, 86679, 184883, 40476, 215108, 89594, 156029, 51729, 285095, 162404, 203643, 171279,
    196975, 12023, 13141, 92977, 155109, 160586, 75876, 127424, 76223, 63961, 10479, 48381, 76246,
    23279, 183861, 112306, 85539, 170324, 170432, 43192, 38991, 224461, 102666, 102698, 135030,
    58164, 147917, 58255, 267394, 267499, 37727, 98960, 253409, 171456, 42666, 42700, 129667,
    41873, 122476, 147414, 48840, 175856, 90439, 289300, 84032, 147747, 160752, 348093, 183952,
    183078, 35079, 119416, 363373, 52290, 183386, 123359, 157356, 129769, 184028, 143584, 140217,
    190742, 343197, 183423, 259681, 346046, 150257, 248458, 20443, 188093, 250110, 194586, 251486,
    246354, 279230]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [27429, 27460, 102348, 50711, 164287, 100700, 170067, 214872, 164239, 152990, 164310, 22782,
    37653, 164246, 136146, 136885, 34164, 54994, 27579, 127113, 119843, 433, 76425, 9229, 154042,
    22971, 175638, 31166, 170185, 170352, 31021, 1468, 111529, 172732, 127214, 103948, 76479,
    173084, 23175, 27959, 48436, 1572, 91046, 175468, 213709, 215108, 156029, 35885, 175599,
    285095, 303620, 120769, 170085, 164764, 76223, 22903, 99617, 64493, 64632, 131120, 188702,
    10055, 183861, 164553, 183017, 184883, 170432, 238209, 196975, 39415, 104023, 153336, 214105,
    98960, 29265, 77040, 82478, 127424, 10479, 48381, 76267, 31444, 28756, 265751, 66475, 93600,
    166111, 99984, 43192, 52806, 263259, 29109, 241618, 242311, 135118, 340900, 14261, 135159,
    226996, 92977, 122925, 192294, 58255, 4502, 101736, 105346, 267499, 14641, 165615, 67943,
    171456, 165750, 49740, 114740, 265782, 183673, 290977, 165882, 171686, 165894, 90351, 281502,
    67515, 30317, 37474, 156699, 252384, 257693, 296766, 167237, 210328, 119416, 297002, 157243,
    79177, 178683, 59225, 189434, 129769, 291621, 143584, 291812, 337541, 167904, 343197, 72039,
    309469, 295681, 150257, 248458, 74077, 188093, 308404, 97762, 142224, 264834, 264876, 188444,
    333308, 276134, 277922, 126897]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32, 27448, 40269, 27429, 22398, 22821, 131336, 164239, 30997, 164310, 164246, 9157, 231172,
    109534, 232091, 127033, 22782, 33830, 82084, 127113, 120111, 261767, 76425, 34164, 184138,
    75734, 226008, 154042, 170980, 10221, 31281, 183173, 741, 120259, 64257, 82260, 85525, 120624,
    38480, 10021, 1468, 104532, 76267, 23279, 10673, 29940, 92293, 99943, 75876, 1572, 23679, 832,
    215108, 82568, 303620, 162404, 120769, 247099, 38991, 232017, 121470, 196975, 13141, 275842,
    135159, 214105, 9212, 35514, 160580, 159319, 76552, 103455, 22903, 1152, 64632, 219633, 23285,
    112306, 170324, 164794, 65069, 207053, 53070, 312667, 327383, 128057, 48695, 121497, 224461,
    121230, 11977, 243870, 242311, 135118, 163144, 135030, 32292, 183292, 128249, 35405, 118194,
    147917, 4427, 33994, 155109, 267394, 105346, 183296, 267499, 235538, 147627, 225787, 42666,
    42700, 129667, 118305, 29205, 122476, 48840, 191739, 175856, 84032, 156699, 160752, 68948,
    183354, 252384, 183365, 139187, 266852, 183384, 157356, 291621, 71032, 143584, 291812, 190742,
    135517, 183423, 124026, 150257, 290310, 329273, 283566, 39875, 344616, 248458, 250631, 151202,
    194531, 308404, 21203, 151489]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32, 27448, 50711, 164287, 131336, 164239, 30997, 164310, 37653, 164246, 136146, 266, 29890,
    27579, 111882, 75848, 40850, 127033, 33830, 75734, 175636, 76425, 34164, 120259, 31021, 741,
    226008, 170980, 1468, 136903, 120624, 76267, 91682, 114098, 82260, 336811, 303620, 281768,
    131904, 134585, 38480, 22903, 222238, 104532, 23285, 56066, 832, 10673, 10694, 213709, 183017,
    181458, 207092, 92101, 120769, 38991, 275842, 33994, 153336, 214105, 42700, 314584, 67515,
    48436, 75876, 251613, 127424, 99617, 10221, 219633, 28756, 164553, 238011, 164794, 53070,
    284167, 238209, 12164, 128057, 166111, 144897, 99984, 51463, 43192, 247447, 181524, 241618,
    135118, 14261, 135159, 135030, 185956, 183292, 128249, 137856, 118194, 185682, 39415, 58255,
    4502, 101736, 235538, 67789, 165750, 173564, 29205, 214433, 122476, 114740, 173900, 165894,
    145741, 25927, 166671, 207371, 37474, 123319, 166682, 156699, 160752, 296452, 43895, 235199,
    257286, 167237, 167343, 52290, 183384, 59225, 189438, 291621, 217129, 193298, 291812, 326701,
    59789, 135517, 299840, 167904, 145123, 283566, 316532, 239728, 151202, 347150, 108101, 308404,
    21203, 328006, 33468]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 40269, 27429, 27448, 22287, 90902, 40281, 27483, 27590, 9129, 127016, 37563, 22398, 40784,
    9157, 54893, 30997, 119843, 153147, 164239, 127033, 33558, 30040, 52946, 219410, 52724, 9212,
    249186, 232091, 22627, 127113, 119900, 214910, 40940, 164310, 158886, 22782, 129930, 320,
    33830, 117778, 53922, 82084, 23091, 131708, 63281, 9865, 111538, 346199, 215054, 229956,
    185117, 272457, 75996, 75734, 35349, 23466, 231172, 120111, 265233, 55643, 29940, 127292,
    9804, 260689, 9611, 234884, 279015, 213709, 181405, 37335, 225997, 22738, 302062, 120116,
    127356, 120259, 49909, 248689, 1648, 75876, 38480, 10851, 23132, 832, 120470, 120165, 64426,
    82260, 35518, 76781, 28722, 31281, 170980, 63777, 222238, 63953, 76619, 1468, 741, 267342,
    196734, 35585, 170324, 219937, 131672, 120624, 10451, 104532, 10221, 76050, 83471, 109773,
    119953, 64285, 129560, 1222, 1264, 219633, 10048, 160557, 65069, 303620, 54404, 93600, 127734,
    247332, 134951, 127855, 121216, 119591, 236891, 115032, 275842, 135030, 14419, 106094, 78440,
    121750, 127938, 170001, 160580, 76552, 10021, 80795, 54060, 63969, 41324, 23698, 271270, 1717,
    155648, 159088, 3336, 12131, 247076, 170607, 257080, 162404, 98573, 281768, 120670, 270276,
    38991, 121470, 183618, 24041, 215341, 38873, 243362, 13141, 181455, 25546, 189059, 32292,
    122121, 92293, 115092, 290807, 2747, 37693, 232830, 4427, 147602, 93089, 118305, 41873, 66425,
    128643, 25958, 41098, 1401, 23679, 1043, 136913, 134931, 1486, 23279, 23285, 117897, 54643,
    56270, 34371, 127616, 327383, 128010, 128057, 247099, 42225, 87055, 252344, 38650, 121497,
    224461, 197445, 121974, 42305, 127839, 57156, 311896, 121560, 181524, 122016, 305021, 156098,
    92892, 191886, 112553, 163144, 207259, 122886, 76747, 66094, 183292, 128249, 115118, 31957,
    33994, 155109, 243556, 14493, 100407, 184220, 183296, 13431, 235538, 83942, 67954, 87566,
    3893, 29176, 129658, 38895, 42700, 29205, 156326, 122476, 222596, 207518, 42780, 58578,
    165932, 52995, 3146, 25001, 81629, 127953, 284830, 84032, 77135, 77143, 156699, 160752,
    183354, 348093, 295207, 267702, 186312, 319324, 139251, 349826, 272655, 174333, 162068,
    256559, 140003, 123404, 189420, 135430, 6270, 140217, 190742, 135517, 123943, 128832, 124026,
    348162, 124364, 259800, 39885, 163036, 250631, 269527, 326941, 316268, 292705, 320154, 316280,
    196004, 312547, 194531, 213339, 234516, 21039, 325195, 182890, 21203, 328002, 151489, 175173,
    316046, 263079, 133450, 327146, 278587, 338603, 206176, 281688, 175365]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [40777, 100631, 246893, 89215, 75535, 52933, 27631, 164329, 22345, 80300, 261767, 52737, 83109,
    35524, 164682, 1087, 22854, 119926, 201, 83148, 320523, 64493, 2153, 89094, 120139, 226152,
    38711, 10180, 131739, 121129, 215391, 166387, 220302, 55102, 129898, 76758, 51675, 1567,
    197358, 10259, 27881, 23055, 80808, 114095, 144462, 40476, 55480, 176383, 33746, 196975,
    243870, 128211, 248945, 105233, 186190, 122204, 68520, 339102, 87330, 278043, 129536, 105605,
    114957, 89891, 77073, 94340, 300363, 347217, 237454, 84631, 128700, 123977, 346046, 134024,
    348066, 248458, 250110, 136540]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [29817, 90939, 75535, 89215, 34759, 164246, 75689, 164329, 34164, 75908, 184138, 163059, 181292,
    82135, 41073, 1087, 184601, 83109, 85828, 64493, 129898, 104443, 38711, 197358, 2153, 64111,
    40476, 215108, 183852, 226996, 261611, 83325, 226008, 226152, 38587, 1152, 76267, 42029,
    176383, 92101, 66025, 65593, 243870, 284321, 185956, 101629, 153606, 267565, 185706, 308848,
    214105, 250538, 121666, 210718, 105529, 87330, 166387, 274891, 67393, 236349, 12926, 43052,
    103016, 315290, 116434, 323074, 157660, 183423, 150257, 348066, 248458, 308404]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [9106, 29817, 246893, 9082, 75535, 89215, 22345, 164246, 75689, 27631, 164327, 52933, 296675,
    91611, 181292, 119926, 83109, 27658, 184601, 23192, 22854, 201, 23007, 55102, 89094, 247305,
    22720, 183136, 232379, 31169, 320523, 38711, 10180, 27881, 56164, 127718, 131739, 121129,
    226996, 121898, 83325, 129898, 104443, 1567, 10259, 23055, 64493, 1087, 119739, 31584, 80808,
    114095, 40476, 11577, 12164, 92101, 51476, 29075, 215740, 185956, 248945, 105233, 186190,
    267486, 121674, 87330, 278043, 220302, 89891, 103016, 274524, 116434, 84631, 123977, 134024,
    348066, 250110]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [9106, 29817, 136146, 89215, 134808, 164246, 75689, 90939, 34164, 27631, 9813, 181292, 119926,
    52933, 91611, 31169, 184601, 22854, 76267, 40850, 396, 83325, 38296, 38711, 10180, 23652,
    27881, 75825, 1189, 10656, 23192, 66025, 226996, 279818, 267486, 121898, 85828, 104443, 38587,
    23055, 1152, 119739, 53031, 104355, 114095, 144462, 89458, 65166, 161099, 92101, 33744, 65593,
    215740, 284321, 135159, 185956, 210185, 185706, 2951, 274891, 4056, 173649, 103016, 274524,
    15942, 302249, 116434, 84631, 254070, 157660, 223035, 289794, 348066, 130200, 269551, 308404,
    308420]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 29817, 27448, 40281, 9142, 27590, 27483, 9129, 127016, 22398, 48200, 34164, 90939, 164329,
    30040, 54893, 164310, 131336, 136146, 27687, 164246, 82084, 52946, 33830, 164239, 143033,
    30997, 214910, 129930, 111882, 52724, 75734, 40850, 127033, 127292, 9863, 9919, 320, 29921,
    181292, 40313, 215054, 9813, 185117, 83271, 120259, 9782, 281747, 40978, 23466, 184601,
    183834, 22738, 119953, 226008, 134056, 117862, 741, 64111, 279015, 213709, 82260, 63281,
    75996, 9804, 120116, 1468, 164003, 832, 129507, 170324, 249186, 83325, 9611, 10451, 64426,
    35585, 37335, 35514, 158902, 28722, 159328, 76619, 104532, 163075, 219633, 23132, 23285,
    76654, 75876, 1043, 63969, 10221, 53031, 76267, 10073, 33856, 200884, 160580, 1648, 170980,
    120624, 56066, 10909, 207092, 131904, 38561, 127356, 38480, 23679, 10021, 22903, 1152, 10673,
    89659, 53070, 171127, 93600, 281768, 270276, 33744, 38991, 165482, 165495, 236891, 215740,
    92293, 290807, 176885, 232830, 4427, 33994, 98936, 176942, 235538, 127938, 121898, 128647,
    114980, 99943, 104443, 38587, 10245, 226164, 222238, 104430, 80795, 41324, 103510, 114157,
    181458, 271270, 165161, 164815, 109905, 189932, 303620, 128010, 162404, 98573, 57684, 120769,
    120670, 87211, 127498, 35956, 66025, 121230, 65593, 181455, 275842, 112553, 122119, 164076,
    152133, 279818, 308848, 226566, 106094, 214105, 236905, 42700, 29205, 274891, 145741, 58630,
    81629, 43052, 25958, 105902, 166682, 159319, 1401, 249224, 37938, 1264, 92530, 164794, 1713,
    173708, 209218, 41501, 65166, 242270, 28865, 12164, 275800, 30234, 92101, 128057, 155749,
    165353, 165443, 25331, 263326, 224461, 42389, 11977, 181524, 135118, 284321, 25546, 135159,
    135030, 226996, 153606, 138064, 183292, 115092, 128249, 14353, 263284, 267565, 137856, 15321,
    39415, 153336, 2756, 42486, 181749, 43386, 43438, 232866, 88516, 48731, 147627, 166338,
    295182, 147637, 29185, 38895, 156326, 4056, 122476, 78520, 191739, 122588, 136325, 137011,
    165894, 57521, 78760, 181623, 15013, 15552, 25927, 3146, 159302, 24947, 195551, 173649, 77822,
    66425, 181881, 127953, 165112, 67507, 163659, 24208, 58676, 77143, 12960, 156699, 160752,
    68948, 338100, 252384, 183365, 192572, 192577, 274543, 139293, 5061, 295258, 204116, 315265,
    295296, 16190, 113159, 350056, 302249, 116434, 318754, 167343, 162870, 87908, 186657, 259331,
    186718, 174375, 183384, 123370, 146076, 244723, 132659, 320910, 17427, 217129, 313988, 193298,
    273489, 6256, 291812, 238900, 337086, 157660, 135517, 351614, 128832, 281913, 223035, 7292,
    145123, 72421, 355115, 124364, 7741, 321019, 316532, 194027, 191080, 352153, 73908, 250631,
    316268, 320154, 316280, 180336, 74101, 299133, 338446, 359175, 188170, 229495, 308404, 208802,
    102066, 180644, 50084, 260458, 328979, 21203, 74545, 328006, 223490, 316046, 278587, 33468,
    131001, 206176, 281688, 274489, 256199, 322921]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40269, 90902, 27429, 22287, 75535, 40784, 9157, 153147, 34759, 85828, 127113, 131708, 9212,
    219410, 40940, 22782, 75908, 75930, 232091, 229956, 120111, 272457, 82135, 117778, 231172,
    40967, 119739, 183173, 119900, 34775, 63512, 1087, 2153, 181401, 247332, 115032, 31169,
    197358, 55743, 129560, 164682, 183852, 170252, 29940, 42029, 31850, 3336, 1817, 13141, 32292,
    35405, 102736, 110119, 25001, 261611, 41098, 76552, 31281, 23351, 10851, 64065, 65069, 176383,
    159088, 312667, 243291, 327383, 127839, 57156, 127855, 243362, 156108, 163144, 66104, 210185,
    147917, 155109, 171386, 105529, 290670, 13640, 41896, 102558, 12926, 93425, 296452, 181913,
    214482, 140003, 189420, 285822, 39875, 292705, 312547, 194531, 21039, 151489, 327146, 175365]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [91395, 50803, 30956, 37653, 27460, 40940, 9157, 230, 29890, 82221, 75908, 113818, 136882,
    27579, 134124, 100621, 75848, 232517, 75934, 175636, 91682, 22855, 40967, 82306, 219661,
    34775, 89404, 89580, 23192, 261611, 1559, 55967, 136903, 170313, 134617, 11084, 50412, 54024,
    181401, 215688, 115032, 102736, 41098, 134585, 80386, 10204, 99617, 164682, 236593, 10694,
    183844, 225058, 3336, 171082, 100295, 243291, 3171, 25000, 123319, 134914, 55743, 104485,
    247058, 63995, 2153, 266914, 170252, 2255, 309559, 215415, 1817, 176759, 12152, 166111, 92113,
    258570, 173516, 263354, 243362, 307480, 247179, 163144, 14261, 32292, 114462, 112608, 36274,
    210185, 110119, 68709, 171442, 290670, 129658, 13640, 262286, 102558, 166671, 93425, 66446,
    138834, 77135, 296452, 336190, 181913, 274524, 330319, 152305, 232390, 189420, 134399, 362639,
    353072, 326701, 59789, 167904, 182432, 195831, 218646, 187974, 182774, 347150, 108101, 188226,
    180567]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9106, 40269, 219399, 90902, 22287, 40784, 27460, 9157, 134808, 153147, 22627, 127113, 33558,
    40940, 272457, 27631, 22710, 75848, 232517, 29890, 38296, 229956, 9363, 85828, 117778, 231172,
    38604, 120165, 29940, 31169, 134617, 11084, 50412, 119900, 131708, 1559, 75825, 119739, 54024,
    23192, 215688, 13141, 115032, 32292, 35405, 102736, 185, 219410, 64011, 31281, 10165, 1420,
    10204, 54060, 64065, 181405, 159088, 3336, 56270, 243291, 327383, 127734, 127839, 173516,
    127855, 121560, 12459, 243362, 163144, 14282, 76747, 112597, 163328, 210185, 155109, 110119,
    121770, 41896, 4751, 25001, 77135, 336190, 181913, 274524, 267702, 15942, 214482, 272655,
    84631, 254070, 140003, 182432, 195831, 289794, 39885, 292705, 269551, 196004, 21039, 314379,
    318107, 327144]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221774, 9106, 219399, 22287, 27460, 22562, 134808, 22627, 88, 127113, 9157, 22710, 29890,
    38296, 117778, 161223, 50803, 351, 22855, 75908, 99645, 261611, 229956, 185194, 232517, 75848,
    31188, 40967, 23381, 247058, 35651, 136882, 104201, 1559, 55966, 164682, 38604, 1189, 219661,
    11084, 181401, 121560, 12459, 32292, 210185, 185, 31281, 99617, 75825, 1171, 119739, 266914,
    170377, 82237, 10694, 156558, 1817, 100295, 232973, 35776, 258570, 127855, 112412, 29108,
    247179, 163144, 14261, 203763, 114462, 112608, 36275, 226581, 171442, 4697, 195493, 13640,
    336190, 274524, 267702, 363750, 139510, 134399, 327730, 167904, 231315, 286446, 187974,
    269551, 318420, 182770, 317243, 108101, 239833, 218841]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [30942, 40281, 102200, 29817, 9142, 126979, 164239, 158853, 164246, 50711, 48200, 134808,
    164287, 100621, 9248, 136146, 54893, 54903, 27579, 40850, 127082, 143009, 164310, 40940,
    30042, 164329, 146651, 29890, 230, 75908, 37653, 51084, 113818, 75848, 111531, 214887, 9470,
    261611, 183136, 91540, 40967, 170155, 164348, 620, 9611, 120116, 9863, 175636, 183152, 134843,
    164416, 131046, 23223, 9782, 137153, 63601, 127214, 226049, 9590, 83271, 83240, 154017,
    226008, 51661, 80386, 130276, 136903, 76592, 38587, 104575, 181321, 28722, 164716, 1234,
    127452, 117862, 265277, 181387, 10951, 163075, 164739, 303389, 22903, 22841, 111564, 41261,
    56066, 76654, 262661, 146859, 183832, 100359, 206327, 1382, 120592, 30186, 23466, 266914,
    213709, 219559, 949, 113824, 10395, 251613, 99617, 164682, 215101, 53031, 164553, 86313,
    164534, 64346, 104773, 1037, 63781, 104485, 109705, 38503, 23863, 247058, 63969, 134931,
    176357, 164609, 164502, 175435, 963, 134642, 86959, 164586, 181401, 103510, 10094, 33677,
    236065, 85392, 183534, 235666, 203587, 10694, 129507, 53988, 241192, 134585, 41098, 164889,
    11688, 2080, 155565, 165145, 2187, 165194, 164815, 89730, 93559, 165233, 65166, 164908,
    109905, 189932, 165257, 4363, 201608, 81236, 25250, 130440, 230017, 262164, 261860, 56413,
    147138, 151986, 147158, 147181, 166175, 51813, 166182, 166192, 211787, 165482, 121523, 52806,
    78228, 191646, 165542, 165562, 166297, 112294, 165161, 164794, 1713, 159137, 184658, 51213,
    66467, 309559, 155709, 165273, 119098, 196267, 23634, 23772, 290471, 56305, 226324, 232776,
    165353, 162660, 166134, 166742, 221554, 164921, 2037, 42167, 235512, 38946, 164953, 164997,
    177210, 284854, 3535, 225108, 165414, 3546, 249090, 165443, 173778, 65550, 57143, 121988,
    50640, 166287, 133683, 183646, 243193, 318883, 132373, 267655, 57279, 211314, 241327, 132399,
    14402, 39415, 161690, 4502, 238101, 214105, 3695, 88516, 161754, 102558, 224908, 165104,
    67515, 165135, 123319, 164764, 89663, 160566, 56246, 284167, 80663, 28865, 12152, 303620,
    12164, 120737, 56303, 165306, 266342, 166076, 166080, 166111, 66533, 120769, 133658, 144897,
    165315, 166730, 2464, 251140, 261288, 322030, 120673, 92231, 49680, 263346, 121232, 25408,
    144972, 231457, 112543, 112553, 284321, 25485, 189013, 240383, 14261, 39370, 25546, 135159,
    226836, 222308, 286868, 93036, 122135, 14353, 36274, 128294, 115188, 33994, 153336, 2756,
    43361, 39467, 251690, 14497, 58818, 51991, 119172, 93201, 165599, 165615, 112729, 4618,
    200379, 132094, 68709, 165738, 29185, 165750, 166387, 238132, 291031, 67099, 114752, 316411,
    68251, 39621, 34021, 215592, 165798, 165032, 25834, 78664, 191783, 112913, 165882, 122774,
    90359, 68838, 202260, 272881, 118945, 177462, 165941, 93425, 207371, 24226, 181897, 91163,
    219992, 166048, 98573, 166719, 112153, 136943, 181455, 92892, 15221, 267468, 189040, 159429,
    92277, 226996, 297703, 176521, 207277, 128287, 276489, 300133, 135191, 235015, 186230, 66811,
    138505, 308848, 106099, 118218, 81435, 160645, 176906, 251618, 192356, 242381, 181775, 48731,
    166313, 166320, 165625, 25662, 166821, 135051, 295182, 221847, 119235, 166383, 138699, 111683,
    265313, 279777, 171442, 68722, 13620, 13640, 144722, 106433, 219880, 43627, 207518, 128563,
    165788, 166457, 48879, 122512, 166968, 165833, 132159, 165855, 166517, 166570, 165861, 165065,
    248788, 114864, 114895, 66382, 24901, 105787, 3095, 137011, 165894, 224392, 159622, 119282,
    24947, 166671, 198114, 128647]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [118459, 166682, 56649, 241618, 132322, 135118, 305021, 138481, 272922, 181589, 3665, 226915,
    148289, 58412, 260836, 128422, 13565, 147627, 41805, 166346, 58959, 25688, 165660, 112768,
    225147, 156276, 166886, 59038, 4689, 4735, 156326, 287284, 4056, 115371, 106520, 66283,
    177061, 121844, 122598, 166473, 186276, 78637, 166947, 156446, 32529, 166505, 173604, 118422,
    166618, 166627, 4230, 127938, 12962, 357913, 156699, 343041, 326572, 68948, 296452, 275857,
    311711, 78868, 294024, 192572, 163697, 78904, 303963, 291199, 275910, 115872, 330926, 260971,
    339833, 263562, 300674, 177920, 192614, 5119, 189274, 178015, 52202, 301701, 263109, 327624,
    166997, 148636, 167008, 167055, 16091, 313085, 198472, 167107, 346795, 343089, 346820, 69864,
    113167, 346843, 69908, 346241, 212148, 346256, 167200, 5333, 160999, 5380, 154616, 167237,
    167251, 321531, 167343, 79008, 291333, 167395, 167411, 167496, 333896, 353390, 186615, 167704,
    332021, 190538, 315426, 186657, 5787, 248840, 227931, 70598, 149410, 224565, 5892, 227981,
    174375, 356044, 94978, 123370, 186777, 186797, 152295, 289318, 317637, 193239, 352879, 336540,
    345669, 160164, 232390, 189420, 182293, 313938, 189438, 17291, 129782, 132659, 340344, 298204,
    296551, 59435, 178755, 362639, 40593, 271546, 264164, 268134, 103661, 196872, 59547, 59566,
    6256, 182336, 267116, 351029, 123528, 238892, 131258, 268255, 283240, 291812, 45043, 186996,
    307870, 284259, 289456, 103676, 135472, 45196, 326701, 271618, 167887, 303442, 276925, 39804,
    129806, 167904, 326065, 346941, 167946, 307975, 124088, 341960, 168357, 158106, 248065,
    291998, 95843, 329538, 60152, 95909, 332690, 168457, 168483, 292072, 18446, 346971, 321019,
    190893, 245341, 339466, 335289, 307233, 72619, 200519, 304989, 259862, 321031, 96081, 140929,
    254680, 196336, 179363, 135717, 152838, 158250, 334543, 271916, 187544, 330200, 158312,
    346984, 302160, 269097, 362943, 357193, 350234, 346122, 311830, 304498, 259969, 274013,
    252052, 128958, 357068, 283762, 60991, 329583, 179596, 204909, 360417, 96482, 269229, 8067,
    310198, 323856, 224130, 168563, 356097, 224626, 61197, 220977, 310212, 237705, 168604, 61402,
    221012, 168662, 194207, 332190, 280872, 290555, 19351, 313133, 168752, 168805, 168822, 324599,
    298840, 225524, 168867, 315854, 168922, 323933, 360443, 229111, 350298, 73366, 335882, 312513,
    205122, 169071, 169082, 277432, 325867, 169098, 336597, 125689, 19893, 245880, 335449, 332776,
    125800, 241908, 169135, 47176, 264738, 134770, 293758, 169145, 169155, 169171, 317886, 158769,
    61715, 169247, 231928, 169263, 180105, 61850, 234350, 337367, 305959, 153467, 97371, 169296,
    169354, 169365, 214760, 169386, 237539, 20267, 158836, 274212, 61909, 357131, 61930, 307335,
    234359, 231315, 343510, 191080, 129002, 129021, 352153, 187974, 347514, 97566, 113349, 296617,
    180323, 246222, 255280, 151265, 246228, 341649, 347150, 108101, 113381, 341607, 325446,
    188140, 20690, 62436, 292773, 308404, 108228, 266731, 108327, 20844, 180592, 255399, 325195,
    208830, 182857, 102070, 180650, 239895, 50084, 169455, 229624, 169494, 315972, 194695, 361463,
    307106, 327870, 133325, 328006, 264862, 169561, 118771, 27164, 151437, 199938, 109115, 169628,
    265106, 266808, 188389, 169676, 276134, 169708, 319899, 111026, 109173, 111812, 169721, 21871,
    169756, 114034, 169772, 341464, 347169, 277922, 33468, 126866, 126897, 338625, 357372, 169898,
    169925, 109470, 118849, 322921]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37c0 : List Nat :=
  [27460, 34164, 102348, 127059, 91395, 170067, 80225, 131568, 30956, 54917, 127148, 200158,
    129884, 134124, 119823, 214872, 82221, 209099, 158867, 54994, 34775, 127101, 129930, 119978,
    119900, 172710, 31021, 119953, 29925, 153257, 35543, 197259, 144434, 215009, 31166, 50258,
    129890, 158902, 170118, 164448, 185089, 83325, 185062, 184814, 155264, 48269, 173121, 83738,
    127421, 127424, 63817, 103468, 326487, 48171, 252600, 75934, 159328, 51151, 112080, 158997,
    190021, 550, 160494, 36121, 164660, 10055, 120544, 114157, 10332, 51051, 171003, 34289,
    224945, 129477, 64426, 120393, 28180, 23317, 52724, 9540, 243074, 23903, 89423, 163414, 82503,
    64662, 183844, 48381, 76267, 164202, 173084, 134905, 111083, 112021, 1207, 170352, 10909,
    64056, 173139, 243113, 246996, 170284, 55967, 134159, 76113, 89703, 146788, 164491, 170229,
    250929, 84088, 49608, 156078, 145881, 154301, 92857, 120249, 86321, 1343, 41371, 219629,
    160538, 2153, 155478, 37335, 103485, 171036, 209218, 51759, 128010, 127766, 133639, 101581,
    197923, 121414, 50451, 164984, 188955, 232175, 252740, 143335, 176574, 198136, 77869, 34458,
    120622, 236593, 35868, 1706, 81111, 155228, 41501, 170432, 171059, 161609, 173753, 155749,
    173413, 173760, 120999, 134225, 162650, 152008, 152923, 54099, 121109, 66025, 307480, 37373,
    177232, 340900, 66049, 317386, 226407, 155951, 147930, 106065, 226566, 36342, 176613, 105429,
    43495, 67853, 170814, 3146, 82478, 3201, 200884, 134914, 135058, 104430, 109640, 170313,
    38936, 11089, 64232, 117814, 173708, 2255, 1805, 238209, 56690, 173734, 57742, 1919, 3491,
    177225, 183582, 223414, 133735, 137764, 165495, 81312, 173830, 121579, 111612, 203756, 203239,
    122925, 263284, 210184, 58200, 181749, 101736, 52593, 144029, 105379, 99681, 92407, 102759,
    30469, 58443, 112800, 129658, 13602, 24643, 274891, 314584, 138299, 177055, 127907, 32464,
    173231, 173920, 283138, 270347, 177148, 171642, 66328, 171686, 99009, 136325, 78760, 251166,
    40552, 154422, 190188, 114962, 177478, 136770, 43791, 315144, 25027, 77902, 41246, 188675,
    10594, 3336, 162385, 2378, 127753, 99984, 131926, 28952, 137751, 11220, 121146, 173823,
    181524, 161661, 37386, 105952, 156117, 92977, 115070, 153606, 98875, 290807, 58119, 98911,
    112645, 98936, 37641, 186057, 58299, 198270, 232866, 190299, 138547, 216177, 37416, 177518,
    156209, 67943, 83931, 51540, 138936, 3991, 106341, 173884, 173564, 110243, 249390, 249393,
    105566, 114740, 78560, 200408, 137892, 4165, 81464, 13737, 87628, 173900, 265782, 171562,
    89831, 29265, 203371, 170876, 247627, 13895, 185398, 173983, 112486, 105768, 24147, 133813,
    251089, 195551, 284653, 127953, 300268, 164091, 15571, 37474, 220392, 118489, 278867, 278903,
    327588, 338100, 321848, 177724, 356601, 177797, 139293, 192597, 15831, 295258, 267809, 174042,
    16107, 257286, 253685, 308955, 348266, 270388, 69940, 206504, 52879, 16310, 148901, 148922,
    212205, 174131, 361519, 220455, 113199, 261985, 5583, 172937, 297987, 174218, 193004, 174224,
    171935, 116748, 193135, 247755, 320834, 238781, 341144, 280222, 330319, 174345, 157243,
    274566, 17196, 139988, 59225, 283177, 351843, 319018, 152305, 295518, 178750, 320910, 348377,
    347447, 204456, 178863, 157408, 334003, 270563, 302716, 212503, 305362, 274816, 337086, 59789,
    225384, 171986, 172003, 174415, 351614, 130150, 299930, 128880, 26438, 347288, 223035, 341310,
    124364, 258071, 310999, 304407, 145666, 353129, 60362, 187453, 179317, 124788, 187514, 163907,
    187535, 276166, 330031, 315722, 337262]
private theorem eq37c0 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0)
  c37c0 = m37c0 := by decide +kernel
private noncomputable def c37c450 : List Nat :=
  [282444, 235348, 362569, 236060, 249119, 252064, 331672, 315036, 260040, 245633, 326847, 35169,
    280746, 8236, 280813, 179689, 150686, 229095, 321116, 46986, 174901, 29605, 50058, 19905,
    187694, 191011, 187772, 229216, 174934, 277554, 169273, 53821, 297469, 357617, 175050, 97449,
    231307, 299050, 110813, 239728, 182774, 189808, 223275, 188226, 304794, 180567, 329847,
    182876, 318107, 108468, 329683, 279584, 264834, 346431, 255515, 219005, 246487, 172539,
    175205, 74881, 363825, 319883, 142735, 29684, 188444, 175242, 181237, 322833, 352064, 142881,
    205600, 314461, 281688, 182984, 175354, 353832, 172689, 175392, 191576]
private theorem eq37c450 : m37c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1,
  0) c37c450 = m37 := by decide +kernel
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0)
  (c37c0 ++ c37c450) = m37 := (fastChain eq37c0 eq37c450)
private noncomputable def c38 : List Nat :=
  [88365, 164264, 75535, 54869, 50850, 9166, 33535, 22408, 129387, 136885, 104121, 31061, 119843,
    51095, 143062, 104162, 34759, 560, 246941, 34274, 23206, 163403, 50908, 131708, 63404, 22971,
    102399, 155257, 76425, 127313, 172732, 76223, 75996, 27959, 127402, 35608, 91923, 56092,
    224194, 76479, 34484, 120292, 120451, 64111, 120490, 175567, 102217, 175722, 51675, 101105,
    175468, 1068, 250444, 181369, 225058, 154241, 242238, 78041, 215688, 102517, 35355, 118891,
    85870, 197358, 89328, 51122, 120333, 120588, 91046, 55849, 23683, 23132, 82237, 183861, 54026,
    342888, 35885, 112143, 152748, 92101, 128021, 185509, 76981, 196975, 118068, 197462, 243362,
    317118, 162755, 153187, 234930, 237121, 104023, 263403, 210248, 30317, 112240, 101090, 55747,
    1048, 76802, 38732, 64632, 10479, 28756, 1525, 170252, 89451, 272817, 65749, 160636, 93600,
    78082, 38653, 11850, 29109, 247179, 115032, 34990, 189059, 164076, 163516, 222404, 164059,
    156146, 192147, 207437, 232839, 192330, 192349, 105346, 226424, 267499, 110119, 202612, 93174,
    93863, 166859, 148084, 171439, 210001, 171456, 171472, 66236, 266980, 34407, 175455, 84376,
    189183, 25879, 59056, 121885, 81629, 224481, 340999, 162821, 250968, 207771, 339177, 296766,
    167027, 329965, 332658, 175927, 332375, 59212, 152335, 59334, 251288, 348484, 130608, 146204,
    172054, 135589, 18228, 150257, 351089, 124419, 326225, 74077, 188093, 194566, 108196, 264876,
    172997, 333308, 191247, 325318, 35256, 202148, 176262]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [38263, 54768, 75388, 50202, 102359, 54869, 75535, 111882, 109525, 50803, 131336, 9415, 102517,
    54825, 22446, 22408, 119843, 80254, 35355, 222134, 75823, 560, 234819, 27771, 63870, 1309,
    146834, 143073, 197358, 172732, 98469, 55849, 136176, 185120, 131608, 111930, 169980, 37976,
    170213, 23206, 225683, 55013, 1048, 175468, 76836, 27959, 170991, 27865, 91046, 10850, 76423,
    111129, 170377, 31444, 104407, 120477, 64643, 76668, 166262, 55025, 31290, 120728, 23586,
    10479, 1181, 55688, 91851, 63848, 303585, 78041, 2384, 92101, 92113, 102890, 121437, 109943,
    76981, 243362, 267565, 14662, 93174, 48436, 31805, 88872, 104525, 51311, 1671, 91021, 101090,
    76792, 49658, 1289, 56092, 82237, 1525, 65749, 155737, 303405, 215688, 170693, 147121, 25295,
    56909, 38653, 235787, 29109, 247179, 101652, 114484, 153187, 122161, 207437, 232839, 192330,
    14639, 103631, 202612, 77657, 339806, 175455, 106629, 177661, 59070, 121885, 297531, 170969,
    132637, 320215, 59334, 251288, 348484, 187072, 124328, 18228, 245203, 150271, 187302, 271876,
    154857, 296658, 326826, 189679, 175535, 218225, 218253, 255041, 241496, 300178, 327810, 62191,
    74077, 103874, 218792, 113402, 270885, 255746, 47818, 175536]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [88365, 32, 9129, 27448, 75535, 54869, 164264, 33535, 22408, 129387, 9323, 232517, 50803,
    104121, 111882, 131336, 266, 31061, 9415, 75734, 111903, 143062, 9919, 22855, 246941, 23206,
    143033, 50908, 35355, 9819, 242946, 155257, 85346, 75823, 127313, 120451, 64111, 34274,
    158976, 120624, 120292, 319, 75996, 1401, 120333, 222238, 1068, 170377, 832, 91682, 50412,
    741, 34484, 111930, 78041, 92101, 281768, 215688, 63281, 120588, 55747, 1087, 1468, 127461,
    23132, 23285, 54026, 170252, 225058, 128021, 247447, 109943, 166262, 34990, 176942, 42700,
    263403, 38561, 82306, 85870, 75876, 38480, 1671, 197358, 51122, 76792, 51153, 38732, 1152,
    52979, 63995, 10221, 279023, 55508, 159350, 119751, 272817, 112143, 100295, 89985, 127498,
    42389, 243362, 317118, 247179, 242321, 13193, 185956, 114462, 215765, 163516, 222404, 164059,
    192349, 110119, 300651, 148004, 93174, 210001, 122476, 114697, 48840, 4197, 59056, 77822,
    314885, 81629, 66446, 210248, 145607, 160748, 336190, 238449, 36497, 177952, 227293, 183954,
    304092, 146076, 40582, 238823, 217129, 313988, 309052, 130608, 135589, 72423, 18228, 124419,
    316532, 20569, 225542, 172466, 48073, 274489]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32, 50202, 52909, 80, 9170, 111882, 22855, 104121, 50803, 54825, 22419, 9323, 54991, 9415,
    99645, 109525, 102517, 232517, 9166, 266, 50244, 22951, 131336, 104149, 234819, 245, 27687,
    75823, 9819, 485, 27865, 120451, 52752, 64690, 120333, 104407, 1536, 102528, 170377, 120292,
    41306, 111930, 22446, 50908, 246941, 63281, 51311, 91021, 101090, 76423, 88939, 1309, 250444,
    64111, 10709, 161223, 86022, 85346, 10013, 104525, 127402, 1671, 120588, 101105, 1068, 1181,
    111129, 237111, 219633, 134105, 120521, 39254, 166262, 58373, 1567, 120624, 38480, 76792,
    91851, 56092, 82237, 1318, 38419, 82395, 92101, 28222, 1948, 290648, 147303, 221576, 38653,
    24060, 42389, 29109, 93668, 39017, 58035, 13193, 31927, 143314, 112597, 215765, 267565,
    192349, 112464, 103631, 105423, 93863, 23007, 155257, 88872, 51675, 75876, 120728, 49658,
    76229, 63995, 1610, 1289, 1525, 183861, 741, 54026, 279023, 35885, 1738, 89985, 2384, 281768,
    196623, 92113, 270275, 2006, 102890, 261734, 262301, 28514, 3452, 128123, 181435, 11720,
    56909, 127780, 170748, 243179, 247179, 242321, 251064, 215752, 122119, 93053, 114462, 92293,
    156146, 112608, 231498, 188821, 78333, 92373, 105331, 106118, 43439, 3712, 58351, 131415,
    2908, 177501, 3875, 163634, 154340, 226625, 128509, 171472, 39585, 133774, 4094, 114697,
    48840, 118141, 4197, 258576, 160670, 68369, 25014, 81629, 66446, 3194, 160748, 336190, 296465,
    238449, 305044, 192577, 177952, 227293, 266863, 192837, 40582, 326028, 294177, 217129, 88615,
    146204, 172054, 323771, 271876, 308123, 320461, 321041, 359837, 18931, 8096, 8415, 19459,
    8559, 334716, 19592, 19604, 73908, 315942, 260333, 113402, 188246, 108246, 182833, 270885,
    225542, 194678, 172466, 49311, 135931, 172506, 260489, 118784, 264876, 175151, 49824, 274489]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42c0 : List Nat :=
  [27460, 50202, 163201, 22446, 102348, 127059, 91395, 170067, 22419, 30956, 100695, 50908, 80225,
    9166, 104121, 131336, 29919, 54825, 54917, 113753, 111882, 9415, 9323, 102517, 127148, 214872,
    129884, 54994, 169980, 266, 75698, 119900, 109525, 222134, 82221, 80254, 31410, 214702, 85346,
    75823, 320, 52944, 27771, 34773, 63351, 245, 185062, 83252, 55211, 98469, 485, 27687, 31021,
    153257, 23007, 104149, 164448, 31438, 30021, 75934, 22951, 170118, 185089, 234819, 109609,
    143032, 127424, 55352, 225671, 88872, 120728, 112080, 1309, 158997, 31805, 159328, 155264,
    10203, 55688, 104407, 185173, 52724, 225683, 63404, 27865, 76423, 102528, 250450, 163414,
    10709, 37976, 111930, 170213, 9540, 160494, 64690, 170377, 63848, 28438, 219661, 83555,
    120477, 161223, 64426, 41306, 82503, 111083, 38419, 1343, 51311, 49658, 101107, 111129, 76113,
    170352, 88939, 10055, 250444, 80573, 129477, 185141, 10357, 170229, 243113, 170207, 55484,
    35868, 102826, 120249, 34458, 104525, 23586, 1181, 1254, 103468, 23929, 56092, 37281, 64111,
    309622, 40490, 143073, 112143, 55013, 1648, 1567, 1671, 55967, 171003, 249224, 34289, 63995,
    54026, 164491, 64643, 23432, 50451, 252740, 170991, 164660, 127402, 76792, 1610, 23477, 38936,
    1318, 183861, 11089, 64056, 303585, 151967, 103485, 170611, 92101, 133639, 53355, 102890,
    170693, 147303, 56527, 121437, 24060, 243179, 166262, 57189, 247179, 247204, 36342, 43439,
    99779, 58373, 177661, 134914, 243074, 160920, 112240, 91021, 101090, 135068, 1207, 104430,
    64632, 91851, 170313, 219633, 1289, 170390, 1525, 171036, 173708, 155228, 243134, 82395,
    171059, 51759, 53268, 238209, 89985, 25150, 130401, 293943, 2384, 128010, 28208, 185509,
    183272, 92113, 83671, 197923, 134225, 56909, 42177, 133735, 137764, 170723, 221576, 38653,
    170748, 235787, 173830, 29109, 32270, 102956, 203756, 253007, 226984, 58035, 112441, 13240,
    143335, 122161, 267565, 207437, 232839, 3627, 144029, 92407, 103631, 183330, 2908, 67849,
    93863, 84241, 67943, 220201, 42710, 138299, 48840, 156382, 258576, 87639, 226668, 238312,
    99009, 57526, 94053, 3146, 198136, 136660, 170969, 160580, 159319, 54634, 51675, 100826,
    76229, 219629, 109640, 160508, 109743, 82237, 164837, 35885, 155816, 33917, 162385, 170585,
    92707, 303405, 57742, 90036, 121280, 120752, 1920, 2531, 252717, 92149, 128123, 11720, 56506,
    81348, 258652, 138054, 203239, 251064, 92977, 122925, 92293, 112597, 36269, 231498, 210184,
    188821, 37641, 291013, 4489, 101736, 92373, 105331, 106118, 52593, 232866, 112464, 300651,
    114544, 216177, 67789, 154199, 145019, 37414, 43508, 30469, 226470, 177518, 32434, 110181,
    3875, 51540, 128492, 261519, 2912, 111281, 171439, 195493, 171472, 118304, 222487, 39585,
    133774, 249393, 4094, 114697, 278722, 106489, 170470, 226652, 81464, 4205, 122590, 171562,
    173231, 170876, 13893, 177148, 171642, 185398, 106629, 105768, 284552, 171686, 252375, 24885,
    171705, 136325, 78760, 160670, 68369, 40552, 121885, 114970, 24978, 216141, 251176, 303334,
    25014, 283070, 127953, 315144, 3194, 67547, 37474, 147748, 112510, 3201, 336186, 340999,
    258124, 238449, 305044, 192576, 285349, 356601, 347408, 227293, 253685, 171833, 347217,
    361519, 297987, 174224, 278121, 280222, 161175, 322229, 107760, 70839, 132637, 363011, 70883,
    152305, 304196, 178732, 295514, 144426, 233535, 217112, 244798, 285766, 337021, 186914,
    302716, 212503, 297204, 187018, 270615, 322317, 59789, 228348, 171994, 172003]
private theorem eq42c0 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0)
  c42c0 = m42c0 := by decide +kernel
private noncomputable def c42c450 : List Nat :=
  [130148, 209909, 172054, 347288, 124328, 143700, 245203, 100215, 310999, 187302, 168475, 79463,
    271876, 154857, 316734, 189627, 60362, 296658, 182542, 179317, 104069, 276166, 302954, 350810,
    179415, 282444, 362569, 308123, 249119, 130684, 232049, 321041, 359837, 260040, 347298,
    271993, 270832, 8110, 286180, 96794, 160381, 8415, 150686, 296011, 158647, 19592, 172332,
    8766, 189679, 288374, 29605, 325114, 301366, 218288, 172431, 277500, 241496, 103305, 300178,
    182774, 182810, 260332, 113402, 223275, 323014, 108246, 97741, 108346, 182833, 270885, 182876,
    338506, 117351, 194674, 255471, 307084, 172467, 255515, 172506, 118784, 264876, 175154,
    357779, 172666, 113580, 172672, 272440, 49824, 205600, 175354, 172689]
private theorem eq42c450 : m42c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1,
  0) c42c450 = m42 := by decide +kernel
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0)
  (c42c0 ++ c42c450) = m42 := (fastChain eq42c0 eq42c450)
private noncomputable def c43 : List Nat :=
  [38263, 75388, 54768, 102359, 22357, 206205, 34759, 89214, 131708, 75714, 34164, 119978, 99645,
    560, 172710, 136176, 209099, 326487, 188597, 63870, 51285, 185120, 23317, 55338, 146378,
    185114, 89133, 10332, 172732, 1048, 91046, 10850, 31444, 37335, 210039, 98432, 104396, 10030,
    175468, 160538, 89423, 76836, 114157, 236593, 76668, 78041, 137411, 137469, 155537, 81312,
    76981, 258561, 121252, 114484, 57284, 263284, 147585, 14662, 102759, 283138, 270347, 27959,
    134159, 98607, 52979, 1087, 2153, 23903, 76267, 120544, 89759, 152046, 173753, 56792, 173413,
    164984, 162654, 223414, 11220, 165495, 202586, 66025, 173823, 121579, 307480, 37373, 25488,
    115045, 135013, 252356, 156117, 101652, 153187, 226878, 147931, 58200, 105379, 190299, 99681,
    202612, 77657, 100049, 89831, 77841, 136770, 77869, 82493, 319018, 204395, 231665, 59334,
    178750, 251288, 320910, 95142, 348484, 6096, 270563, 150271, 310082, 302152, 201867, 326824,
    273962, 273991, 212974, 331672, 18977, 187772, 107992, 363825, 313327, 203132, 117669, 281688,
    173066]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [38263, 75388, 54768, 50684, 40262, 91368, 49457, 63153, 63274, 102359, 22357, 91503, 206205,
    131708, 89214, 80530, 136176, 209099, 34759, 75714, 9919, 172710, 55442, 50796, 214968, 9645,
    172732, 188597, 200163, 51285, 127371, 55338, 151941, 185114, 91046, 29941, 210039, 98432,
    99645, 22621, 10030, 1048, 10850, 100865, 31444, 35390, 35691, 137469, 81316, 76981, 258561,
    171308, 114484, 57284, 58351, 14662, 104396, 134159, 98607, 175468, 52979, 2153, 55679, 76836,
    54578, 76668, 144135, 89759, 137411, 152046, 155537, 220061, 137534, 223414, 11220, 37373,
    25488, 39016, 337511, 99766, 3571, 147931, 176588, 99681, 202618, 270347, 99799, 77841, 59334,
    223924, 26300, 348484, 6096, 357393, 239053, 245263, 341371, 338279, 326824, 273962, 18977,
    343561, 107952, 107992, 313327]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [50684, 40262, 52909, 9170, 80, 34164, 232517, 127101, 119978, 48171, 50796, 40921, 50803,
    99645, 209099, 50244, 172710, 119953, 51051, 214968, 104386, 41388, 114157, 297, 219514,
    200163, 63870, 10013, 120624, 326487, 161048, 51285, 1536, 237111, 117847, 158902, 38480,
    120588, 89423, 120544, 170525, 146788, 10332, 134105, 120393, 35691, 23317, 37335, 197972,
    83325, 173121, 86321, 2153, 76267, 236593, 152046, 144270, 155749, 164984, 81316, 66025,
    101245, 42389, 171308, 39017, 143314, 215765, 263284, 3737, 58351, 129658, 270347, 37938,
    23903, 237739, 176316, 114098, 120451, 173139, 172816, 1706, 81111, 1805, 196211, 196623,
    173753, 2006, 3491, 162650, 11220, 173465, 121579, 307480, 138385, 37373, 226755, 25488,
    13193, 215752, 203693, 93053, 112608, 78333, 105353, 105379, 99681, 3712, 138934, 3987,
    226625, 214433, 105566, 89831, 173983, 251166, 283041, 66446, 284653, 77869, 177952, 237644,
    224929, 52879, 192837, 17196, 40582, 320910, 157408, 274816, 220771, 318703, 341310, 7292,
    264325, 331672, 315036, 245633, 326847, 8236, 280813, 298725, 50058, 299050, 315942, 343561,
    180374, 225542, 346431, 219005, 135931, 260489, 172539, 281688, 274489]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75388, 54768, 50684, 52527, 52909, 40262, 80, 102359, 49457, 49501, 22357, 131708, 99645,
    50796, 40921, 34759, 89214, 34164, 50740, 50803, 321822, 200163, 246941, 158968, 219514,
    297188, 117847, 55338, 158902, 10013, 51285, 38480, 10850, 10332, 261698, 35691, 23317,
    272472, 258561, 98432, 104386, 120624, 41388, 23903, 37960, 170525, 237739, 176316, 137469,
    3452, 50437, 81316, 210039, 171308, 39016, 248950, 58351, 52979, 237111, 76267, 89358, 91833,
    1805, 137411, 82595, 196211, 196623, 173753, 155537, 2006, 42144, 3491, 197972, 202586, 66025,
    25488, 337511, 215752, 143314, 112591, 3579, 176588, 78333, 105353, 58317, 3712, 173983,
    283041, 66446, 271259, 107011, 361555, 40582, 320910, 17446, 6096, 338279, 264325, 201867,
    326824, 273991, 212974, 319633, 331672, 18977, 343561, 107952, 180374]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221774, 32, 27448, 27460, 80, 34164, 75545, 249186, 22855, 111882, 23007, 99645, 242801,
    214910, 9323, 119823, 119978, 158867, 129930, 232517, 200158, 266, 54991, 127059, 48269,
    52724, 75823, 319, 131336, 119953, 50803, 144434, 27687, 83325, 134056, 245, 22738, 127101,
    63281, 197259, 9813, 111903, 31805, 230647, 120451, 64111, 51051, 22951, 35585, 143033, 297,
    159328, 84088, 91838, 246996, 158902, 252600, 832, 34484, 120292, 161223, 86022, 120393,
    111930, 246941, 86321, 1401, 120624, 34289, 114098, 146788, 10332, 10013, 1567, 120333,
    120588, 101105, 1152, 89580, 219633, 89423, 173139, 265294, 120521, 38561, 164660, 27865,
    155264, 155478, 757, 55499, 120249, 1343, 88872, 104525, 1671, 171003, 249224, 75825, 170377,
    1318, 114157, 250929, 92293, 134914, 127402, 38480, 76792, 1068, 1468, 1264, 10217, 127461,
    76267, 1289, 51759, 336811, 171127, 128010, 12297, 39254, 50451, 164984, 188955, 40399,
    317118, 284204, 114462, 183292, 215765, 112608, 267565, 210185, 36342, 43438, 176613, 300651,
    92407, 105429, 3737, 58351, 200884, 75876, 49658, 1207, 38732, 23875, 1171, 1610, 37938,
    38938, 23285, 219661, 10909, 271270, 1738, 49608, 53070, 89985, 144268, 92101, 162404, 281768,
    133639, 155749, 1948, 2006, 2026, 153159, 290648, 2051, 25295, 56909, 57845, 92799, 222529,
    220085, 25299, 247447, 24060, 243179, 66025, 42389, 53397, 12511, 65593, 29108, 242321, 37373,
    37386, 66049, 39017, 13193, 127861, 122119, 152133, 263284, 15321, 188821, 106065, 78333,
    43386, 105331, 198270, 232866, 183296, 131415, 226625, 195493, 274891, 105566, 3008, 48840,
    4197, 159319, 41371, 104430, 63995, 160498, 173708, 81111, 152748, 171082, 2378, 251520,
    30234, 2384, 57742, 90036, 127766, 173753, 3408, 92113, 99984, 65851, 170693, 261734, 262301,
    28514, 3452, 3491, 166757, 134626, 152008, 133735, 54099, 56485, 87437, 173465, 263326,
    127780, 234993, 32270, 247179, 152782, 105952, 203756, 232806, 222367, 215752, 250948, 153606,
    143314, 231498, 58180, 267379, 98936, 112679, 92373, 192349, 106118, 105379, 3726, 211080,
    175728, 154199, 43509, 2908, 67853, 84241, 307502, 177501, 156209, 67969, 93933, 159559,
    173884, 29205, 249393, 114697, 3029, 78560, 191739, 200408, 4165, 257654, 87618, 231829,
    258576, 160748, 330352, 336190, 296465, 192471, 238449, 274524, 334356, 192597, 177952,
    267809, 204116, 16190, 307716, 52879, 212205, 347239, 178224, 113199, 146076, 291533, 351843,
    319018, 40582, 178742, 134399, 320910, 190731, 17427, 327730, 347447, 238823, 217129, 313988,
    274603, 6170, 178863, 157446, 309052, 88615, 274816, 347276, 6405, 337086, 351614, 318703,
    146204, 280530, 26438, 212646, 281913, 341310, 338258, 179270, 305807, 179317, 286061, 18655,
    312407, 330031, 269003, 315722, 337262, 124950, 362569, 241437, 331672, 348812, 315036,
    363434, 18931, 245633, 72964, 141160, 35169, 8096, 61158, 199053, 96794, 350841, 174732, 8559,
    130728, 8633, 348901, 290742, 19604, 229301, 73908, 315942, 316268, 239728, 318420, 320148,
    33310, 316280, 262988, 260333, 317243, 299133, 20569, 310833, 180534, 239886, 270885, 225542,
    349223, 194678, 135891, 346417, 113452, 21203, 113474, 219005, 74545, 47573, 260489, 97932]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27590, 22398, 9129, 131568, 30956, 129884, 209099, 91395, 33830, 22444, 80225, 102348, 136882,
    82221, 127313, 127148, 33584, 23206, 31061, 34274, 63489, 9804, 35283, 242894, 160538, 23132,
    243113, 222238, 10055, 10604, 111083, 164076, 75934, 55967, 10245, 51151, 41324, 170313,
    89703, 10073, 236593, 237902, 183844, 3336, 171225, 282991, 121024, 232175, 38991, 307480,
    35003, 137856, 4427, 32378, 99681, 105423, 93174, 129658, 314584, 78520, 158976, 104201,
    243074, 160494, 83738, 76802, 219629, 76619, 120544, 10673, 155228, 275800, 128021, 1958,
    146604, 197923, 30100, 11220, 34990, 138064, 128249, 58147, 37641, 4479, 52593, 148004, 37416,
    51540, 160752, 338100, 35064, 295258, 16310, 220455, 152305, 249785, 178822, 270960, 135517,
    7074, 160208, 174489, 135589, 315617, 7292, 351949, 158303, 46314, 249119, 280746, 316303,
    182774, 188226, 180567, 255515]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22370, 22446, 185, 30956, 209099, 80225, 131568, 104121, 129884, 54825, 91395, 22419, 102348,
    54917, 127148, 82221, 9804, 55528, 9415, 164202, 31021, 104149, 321822, 234819, 51311, 56092,
    243113, 23432, 214702, 75934, 111129, 10055, 170390, 104407, 224204, 10709, 134905, 111083,
    35651, 138859, 55967, 64690, 41388, 170313, 120544, 82237, 161048, 35691, 183844, 171036,
    28222, 197923, 102890, 282991, 128123, 147303, 197972, 31748, 307480, 110014, 176574, 101736,
    99681, 105423, 58373, 129658, 118367, 243074, 160494, 1536, 134159, 219629, 1299, 1525,
    236593, 53042, 112143, 156064, 162385, 1958, 134225, 11220, 166262, 93668, 122881, 92977,
    122925, 143335, 290602, 37641, 52593, 105353, 43495, 93863, 306221, 51540, 171456, 13602,
    122557, 338100, 305044, 295258, 237644, 183954, 220455, 152305, 293322, 294177, 285817,
    249785, 172003, 160208, 160232, 174489, 7221, 18551, 60414, 286035, 124788, 189658, 282444,
    249119, 232049, 321041, 359837, 298725, 188059, 182774, 188226, 282383, 255515, 135931]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [27590, 22398, 127016, 22370, 9129, 22444, 185, 100727, 209099, 33830, 101, 127240, 23206,
    30997, 136882, 22419, 75495, 33584, 127148, 127313, 1571, 23381, 10283, 9804, 127292, 320,
    351, 143060, 463, 242894, 120259, 163409, 55528, 52944, 185117, 170980, 10204, 222238, 76619,
    64199, 35651, 138859, 118367, 82084, 158976, 127356, 64690, 119739, 41324, 104532, 120544,
    89703, 10073, 10673, 161048, 34954, 133984, 191858, 197997, 203763, 164076, 36268, 137856,
    58147, 232830, 105423, 314584, 78520, 64011, 1536, 83738, 10245, 10165, 1043, 76802, 170498,
    1189, 82237, 10604, 183844, 275800, 232973, 128021, 1958, 43162, 146604, 2076, 30100, 2111,
    42214, 11220, 87211, 258570, 11977, 115054, 128249, 112597, 43806, 4425, 4477, 105353, 2841,
    148004, 122588, 267702, 43970, 295296, 293322, 71005, 135517, 7078, 135589, 315617, 7292,
    60414, 179355, 351949, 189658, 46314, 60995, 274684, 331374, 61179, 316303, 239833]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [40262, 27590, 22394, 22370, 22446, 185, 101, 80225, 22419, 102348, 136882, 75495, 82221, 351,
    9804, 463, 10283, 321822, 1571, 31021, 234819, 10339, 55528, 52944, 104149, 320, 222238,
    111129, 10055, 104407, 11056, 10709, 35651, 55394, 138859, 164076, 99681, 118367, 127292,
    51285, 1638, 1043, 41388, 1254, 170498, 1189, 10073, 170390, 1525, 809, 224204, 161048, 35691,
    272467, 162385, 232973, 28222, 128123, 133984, 287103, 31748, 92209, 130508, 110014, 197997,
    137856, 105423, 2841, 4115, 403, 64011, 34458, 160494, 1536, 10245, 10165, 119739, 1299,
    82237, 53042, 185509, 235989, 1859, 1958, 2531, 146604, 28928, 2076, 282991, 2111, 121024,
    24479, 87211, 58056, 122881, 337511, 115081, 203763, 122925, 128249, 112597, 143335, 36268,
    189119, 257607, 290602, 155106, 4477, 291013, 52593, 105353, 210193, 148004, 258798, 284602,
    306221, 51540, 114620, 171456, 148305, 122557, 15692, 4899, 43970, 44022, 16448, 293322,
    153906, 59490, 285817, 249785, 157405, 128786, 270960, 160232, 174488, 7221, 7292, 18551,
    33017, 60414, 189658, 46314, 249119, 359837, 19572, 316303, 188059, 294642, 30800]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221774, 32, 40262, 27460, 50684, 22370, 80, 34164, 9170, 22446, 249186, 170067, 185, 54825,
    102348, 111882, 9415, 23007, 99645, 232517, 80225, 22419, 91463, 9323, 266, 82221, 320,
    131336, 85346, 485, 52944, 144438, 321822, 50803, 119967, 262252, 143032, 197259, 234819,
    27687, 297, 9819, 109609, 104407, 104149, 83325, 158902, 200163, 51311, 111129, 55352, 120451,
    64111, 249224, 1309, 10709, 51051, 111928, 214702, 245, 75823, 31805, 1571, 159328, 34289,
    1254, 164574, 243113, 246941, 31021, 10013, 101105, 28438, 56092, 114157, 170525, 134105,
    161048, 35691, 35651, 35585, 34458, 160920, 1536, 80491, 120588, 1420, 1181, 88939, 219633,
    38936, 219661, 176316, 146788, 161223, 10332, 200884, 86321, 51285, 160494, 120624, 1671,
    1152, 1068, 41388, 37938, 170377, 10055, 170390, 1525, 757, 55528, 36342, 52593, 134914,
    88872, 1648, 75876, 1567, 104525, 164660, 76267, 1289, 1318, 114098, 51759, 25150, 92101,
    170693, 51767, 133735, 25299, 293967, 93668, 58035, 138859, 143335, 78333, 43438, 105353,
    300651, 3737, 3016, 1014, 1343, 127402, 76792, 49658, 120622, 83336, 1610, 160508, 112080,
    32192, 23432, 282537, 42085, 162385, 238209, 89985, 303405, 57742, 28222, 120752, 196623,
    135074, 1958, 2006, 2026, 197923, 3452, 261895, 3491, 50451, 164984, 128123, 147303, 287103,
    222529, 197972, 24060, 172759, 243179, 66025, 101245, 53397, 12511, 247179, 242321, 226755,
    13167, 39017, 110014, 197997, 203693, 215765, 112608, 267565, 290602, 176588, 4442, 92373,
    105331, 232866, 92407, 103631, 105423, 58351, 183330, 226625, 195493, 48840, 4197, 258576,
    159319, 104430, 237111, 23903, 103468, 82237, 151967, 81111, 53042, 82395, 33917, 171082,
    164208, 173730, 162404, 57684, 90036, 185509, 3408, 92113, 2531, 252717, 92149, 262301, 53104,
    25295, 203673, 56909, 134626, 173465, 24479, 87211, 263326, 127780, 220152, 166262, 171308,
    121252, 29108, 138385, 25488, 251064, 112441, 122881, 337511, 215752, 115081, 122119, 122925,
    143314, 114462, 92293, 112597, 189119, 231498, 58180, 3579, 257607, 188821, 291013, 51972,
    106118, 144029, 138547, 3712, 171323, 154199, 271316, 37414, 43509, 306221, 3875, 67969,
    159559, 114620, 163634, 114627, 2966, 171438, 171472, 118304, 274891, 293973, 114697, 219901,
    3029, 200408, 257654, 90308, 122557, 160748, 336190, 340999, 238449, 305044, 192577, 274524,
    107011, 4899, 161975, 307630, 5061, 177943, 361555, 177952, 227293, 44022, 237644, 171785,
    183954, 307716, 347239, 220455, 140065, 295497, 217072, 140082, 59316, 295514, 40582, 305754,
    144426, 293322, 320910, 217112, 294177, 17446, 327730, 59490, 267058, 285817, 249785, 44937,
    262007, 157405, 143591, 88615, 322317, 6405, 341540, 178930, 314039, 123912, 149908, 160232,
    7221, 7292, 271876, 60414, 179317, 286035, 189658, 268966, 302954, 249119, 130684, 321041,
    359837, 331672, 315036, 245633, 141160, 270836, 297082, 8096, 61158, 8236, 363314, 298725,
    96794, 8615, 8633, 348901, 19572, 320363, 315942, 343561, 318420, 188059, 182810, 262988,
    108186, 310833, 108246, 294642, 97741, 182833, 270885, 255515, 219005, 135931, 172506, 219024]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [49457, 30956, 91395, 9166, 200158, 129884, 129930, 127059, 54991, 54917, 119978, 127148,
    222134, 120728, 41306, 76423, 102528, 89358, 120393, 127101, 250444, 326487, 52724, 63281,
    158968, 120249, 1401, 64632, 111083, 127608, 49608, 144270, 155749, 270275, 83671, 210185,
    112464, 99681, 58373, 131415, 118367, 109525, 22738, 75934, 243074, 51675, 170991, 1207,
    91851, 109743, 23285, 236593, 832, 173139, 307386, 133639, 131904, 173753, 39254, 134225,
    252740, 42389, 152782, 105952, 247204, 13193, 92977, 156146, 36269, 263284, 101736, 112679,
    58317, 220201, 51540, 111281, 249393, 4115, 118141, 5231, 52879, 113199, 363011, 190731,
    244798, 17427, 274603, 274816, 172003, 318703, 146206, 172054, 174489, 212646, 341310, 323771,
    294812, 276166, 315722, 282444, 362569, 7996, 18931, 182774, 188246, 225542, 113474]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [37191, 49457, 219399, 30956, 89214, 49501, 9166, 91395, 129884, 163201, 185062, 222134, 50740,
    35282, 76423, 102528, 10283, 89358, 52724, 113753, 127196, 1638, 37960, 250444, 250450,
    309622, 40490, 158968, 155264, 10203, 64632, 23477, 111083, 127608, 270275, 30111, 252740,
    247204, 102743, 112464, 58373, 109525, 234878, 243074, 51675, 170991, 120728, 112240, 1207,
    91851, 109743, 237739, 257202, 104283, 128033, 307386, 134225, 173830, 252850, 175725, 102956,
    92977, 137848, 36269, 122161, 99779, 58317, 220201, 111281, 42710, 53203, 226652, 52879,
    70839, 363011, 70883, 285721, 223924, 337021, 193353, 157409, 172003, 341310, 201867, 276166,
    358381, 362569, 308123, 330689, 260302, 108346, 338506]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [27448, 22498, 214910, 101, 91395, 129930, 200158, 75495, 235933, 136882, 54991, 56187, 134056,
    1638, 89358, 463, 1401, 1043, 89580, 10283, 52720, 127101, 1264, 133984, 164076, 403, 319,
    63281, 104201, 155264, 75825, 23875, 1468, 10217, 257063, 127461, 1189, 23285, 832, 809,
    23164, 120393, 144270, 128010, 232973, 155749, 30111, 152133, 102743, 58373, 2841, 131415,
    4115, 118367, 148305, 22738, 258497, 64011, 38561, 119751, 336811, 211796, 281768, 235989,
    133639, 131904, 173753, 1948, 39254, 215540, 42389, 130508, 203763, 36268, 263284, 112679,
    175728, 258798, 51540, 249393, 191739, 262767, 118972, 15692, 148567, 5231, 16448, 223924,
    190731, 17427, 274603, 6170, 178863, 274816, 347276, 318703, 146206, 174488, 212646, 341310,
    320422, 315722, 362569, 46381, 7980, 7996, 363434, 18931, 72964, 130200, 225542, 113474]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37191, 49457, 219399, 222134, 49501, 101, 9166, 54991, 235933, 185062, 75495, 234885, 56187,
    35282, 37960, 76423, 1264, 102528, 89358, 52720, 50740, 127101, 37261, 127196, 1638, 1043,
    230894, 23477, 10283, 250444, 309622, 24015, 319, 64632, 87102, 127461, 23285, 160526, 23164,
    127608, 242006, 12267, 144270, 270275, 30111, 230716, 104876, 247204, 102743, 112464, 58373,
    136882, 258497, 64011, 1401, 51675, 120728, 75825, 91851, 109743, 832, 257202, 104283, 210608,
    336811, 211796, 128033, 307386, 131904, 39254, 37922, 252740, 42389, 252850, 152782, 102956,
    130508, 137848, 36269, 101736, 112679, 58317, 93159, 220201, 111281, 4115, 53203, 226652,
    148305, 333799, 5231, 70883, 17427, 251326, 267131, 178863, 360561, 172003, 318703, 146206,
    286061, 320422, 276166, 362569, 308123, 46381, 7996, 18931, 8277, 130200, 260302, 188246]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,3,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,1,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,3,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-1,-2) (1,1,0) R11.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.NegZ
